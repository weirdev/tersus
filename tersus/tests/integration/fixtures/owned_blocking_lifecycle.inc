// Injected into std::async only by check-owned-blocking-integration.sh.
import std::core::types { List, Option, Result };
import std::core::ownership { Clone, Drop, System };
import std::core::storage { listByteSlicePtr };
import std::word { toByte };
import std::eq { Eq };
import std::io::io { IoErrorKind };
import std::arc { Arc };
import std::atomic::atomic { AtomicInt, Ordering, load64Ord, store64Ord };
import std::sync::locks { Mutex, MutexToken, mutexTryLockAddr, unlockMutex };
import std::sync::park { defaultBackend };
import std::sync::ownedBlockingProbeMutex { ownedBlockingMutexAddr };
import std::sync::channel { MpmcChannel, RecvResult, SendResult };
import std::async::blocking {
    OwnedBlockingFuture,
    OwnedBlockingHandle,
    OwnedBlockingJob,
    OwnedBlockingMutex,
    OwnedBlockingPhase,
    OwnedBlockingSender,
    OwnedBlockingState,
    OwnedBlockingWork,
    dupOwnedBlockingSpec,
    reconcileOwnedBlocking,
    releaseOwnedBlockingValue,
    snapshotOwnedBlockingSpec,
    spawnBlockingOwnedOnFixed
};
import std::async::fs { AsyncFile, SharedFd, sharedFdNew, asyncWriteAtBufOn };
import std::pool { FixedThreadPool, PoolError };
import std::pool::ownedBlockingProbePool { ownedBlockingCloseQueue };
import std::os::linux { Memfd };
import std::sys::linux { pageAlloc, pageFree, sysFcntl };
import std::task::task { Context, Poll, RawWaker, RawWakerVTable, Waker };
import std::thread { Thread };
import std::future::future { Future };
import std::async::block { blockOn };

struct OwnedLifecycleInput {
    id: Int,
    drops: Arc<AtomicInt>,
};

impl Drop for OwnedLifecycleInput {
    fn drop(self: Self) -> Int {
        d = (*self.drops).fetchAdd(1, Ordering::AcqRel);
        return 0;
    };
};

enum OwnedLifecycleWork {
    Plain,
    Gated { fd: SharedFd, started: MpmcChannel<Int>, gate: MpmcChannel<Int> },
    Unclaimed { fd: SharedFd, calls: Arc<AtomicInt> },
};

impl OwnedBlockingWork<OwnedLifecycleInput, OwnedLifecycleInput> for OwnedLifecycleWork {
    fn runOwned(self: Self, input: OwnedLifecycleInput) -> OwnedLifecycleInput [{ }] [{ }] ~ {
        match self {
            OwnedLifecycleWork::Plain => { },
            OwnedLifecycleWork::Gated { fd: fd, started: started, gate: gate } => {
                e = started.send(1);
                g = gate.recv();
                if sysFcntl(fd.fd(), 1, 0) < 0 { d = intrinsic::trap(1); };
            },
            OwnedLifecycleWork::Unclaimed { fd: fd, calls: calls } => {
                d = (*calls).fetchAdd(1, Ordering::Relaxed);
            },
        };
        return input;
    };
};

struct OwnedLifecycleFixture {
    inner: Arc<OwnedBlockingMutex<OwnedLifecycleInput, OwnedLifecycleWork, OwnedLifecycleInput>>,
};

impl OwnedLifecycleFixture {
    fn new(input: OwnedLifecycleInput, work: OwnedLifecycleWork) -> (Self, OwnedBlockingFuture<OwnedLifecycleInput, OwnedLifecycleWork, OwnedLifecycleInput>, ClosureOnce<fn() -> Int>) [{ }] [{ }] ~ {
        ghost sp = snapshotOwnedBlockingSpec(&input);
        ghost spMut = dupOwnedBlockingSpec(&sp);
        ghost spHandle = dupOwnedBlockingSpec(&sp);
        inner = Arc::new(OwnedBlockingMutex::new(OwnedBlockingState<OwnedLifecycleInput, OwnedLifecycleWork, OwnedLifecycleInput> {
            phase: OwnedBlockingPhase::Queued { job: OwnedBlockingJob<OwnedLifecycleInput, OwnedLifecycleWork> { input: input, work: work } },
            waker: Option::None,
        }, ghost spMut));
        sender = OwnedBlockingSender<OwnedLifecycleInput, OwnedLifecycleWork, OwnedLifecycleInput> { inner: inner.clone() };
        let task: ClosureOnce<fn() -> Int> = move fn(self) -> Int ~ { return sender.run(); };
        return (Self { inner: inner.clone() }, OwnedBlockingFuture<OwnedLifecycleInput, OwnedLifecycleWork, OwnedLifecycleInput> {
            inner: Option::Some { value: OwnedBlockingHandle<OwnedLifecycleInput, OwnedLifecycleWork, OwnedLifecycleInput> { inner: inner, spec: spHandle } },
            spec: sp,
        }, task);
    };

    fn reject(self: &Self) -> Int [{ }] [{ }] ~ {
        return reconcileOwnedBlocking(&*self.inner, Result::Err { error: PoolError::SpawnFailed });
    };
};

fn ownedLifecycleRetainedRejection() -> Bool [{ }] [{ }] ~ {
    opened = Memfd::create("owned-rejection", false);
    if !(opened is Result::Ok) { return false; };
    fd = (opened as Result::Ok).value.intoRawFd();
    sfd = sharedFdNew(fd);
    jobFd = sfd.share();
    file = AsyncFile { sfd: sfd };
    drops = Arc::new(AtomicInt::new(0));
    calls = Arc::new(AtomicInt::new(0));
    (fixture, future, retained) = OwnedLifecycleFixture::new(OwnedLifecycleInput { id: 71, drops: drops.clone() },
        OwnedLifecycleWork::Unclaimed { fd: jobFd, calls: calls.clone() });
    d = fixture.reject();
    // Neither running the retained closure nor polling the bridge may be needed for close.
    closed = blockOn(file.close());
    dRun = retained();
    r = blockOn(future);
    if !(r is Result::Err) { return false; };
    (input, err) = (r as Result::Err).error;
    id = input.id;
    dropped = releaseOwnedBlockingValue(input);
    return id = 71 && err is PoolError::SpawnFailed && closed is Result::Ok
        && sysFcntl(fd, 1, 0) < 0 && (*calls).load(Ordering::Acquire) = 0 && (*drops).load(Ordering::Acquire) = 1;
};

fn ownedLifecycleClaimWins() -> Bool [{ }] [{ }] ~ {
    opened = Memfd::create("owned-claimed", false);
    if !(opened is Result::Ok) { return false; };
    fd = (opened as Result::Ok).value.intoRawFd();
    sfd = sharedFdNew(fd);
    jobFd = sfd.share();
    file = AsyncFile { sfd: sfd };
    let gate: MpmcChannel<Int> = MpmcChannel::bounded(1);
    let started: MpmcChannel<Int> = MpmcChannel::bounded(1);
    drops = Arc::new(AtomicInt::new(0));
    (fixture, future, task) = OwnedLifecycleFixture::new(OwnedLifecycleInput { id: 72, drops: drops.clone() },
        OwnedLifecycleWork::Gated { fd: jobFd, started: started.share(), gate: gate.share() });
    let rejected: Result<Int, PoolError> = Result::Err { error: PoolError::SpawnFailed };
    t = Thread::spawn(move fn(self) -> Int ~ { return task(); });
    e = started.recv();
    d = reconcileOwnedBlocking(&*fixture.inner, rejected);
    cx = Context::fromWaker(Waker::noop());
    pending = future.poll(&mut cx) is Poll::Pending;
    close = file.close();
    closePending = close.poll(&mut cx) is Poll::Pending;
    released = gate.send(1);
    j = t.join();
    closed = blockOn(close);
    r = blockOn(future);
    if !(r is Result::Ok) { return false; };
    input = (r as Result::Ok).value;
    id = input.id;
    dropped = releaseOwnedBlockingValue(input);
    return id = 72 && pending && closePending && closed is Result::Ok && sysFcntl(fd, 1, 0) < 0
        && e is RecvResult::Value && released is SendResult::Sent && (*drops).load(Ordering::Acquire) = 1;
};

fn ownedLifecycleTryLock(addr: Int) -> Bool [{ }] [{ }] {
    t = mutexTryLockAddr(addr, defaultBackend());
    return t.withAcquired(false, fn(token: MutexToken) -> Bool {
        d = unlockMutex(token);
        return true;
    });
};

struct OwnedLifecycleQueueProbe {
    lockAddr: Int,
    entered: Arc<AtomicInt>,
};

impl Drop for OwnedLifecycleQueueProbe {
    fn drop(self: Self) -> Int {
        if ownedLifecycleTryLock(self.lockAddr) {
            return (*self.entered).store(1, Ordering::Release);
        };
        return 0;
    };
};

impl OwnedBlockingWork<OwnedLifecycleInput, OwnedLifecycleInput> for OwnedLifecycleQueueProbe {
    fn runOwned(self: Self, input: OwnedLifecycleInput) -> OwnedLifecycleInput [{ }] [{ }] ~ {
        d = intrinsic::trap(1);
        return input;
    };
};

fn ownedLifecycleRealRejection() -> Bool [{ }] [{ }] ~ {
    pool = FixedThreadPool::new(1, 1);
    lockAddr = ownedBlockingCloseQueue(&mut pool);
    entered = Arc::new(AtomicInt::new(0));
    drops = Arc::new(AtomicInt::new(0));
    let future: OwnedBlockingFuture<OwnedLifecycleInput, OwnedLifecycleQueueProbe, OwnedLifecycleInput> = spawnBlockingOwnedOnFixed(&pool, OwnedLifecycleInput { id: 77, drops: drops.clone() },
        OwnedLifecycleQueueProbe { lockAddr: lockAddr, entered: entered.clone() });
    reenteredBeforePoll = (*entered).load(Ordering::Acquire) = 1;
    closed = pool.shutdown();
    res = blockOn(future);
    if !(res is Result::Err) { return false; };
    (input, err) = (res as Result::Err).error;
    id = input.id;
    dropped = releaseOwnedBlockingValue(input);
    return id = 77 && err is PoolError::Shutdown && reenteredBeforePoll && closed is Result::Ok
        && (*drops).load(Ordering::Acquire) = 1;
};

fn ownedLifecycleNoop(p: Addr<Byte>) -> Int [{ }] [{ }] { return 0; };
fn ownedLifecycleWakeA(p: Addr<Byte>) -> Int [{ }] [{ }] {
    return store64Ord(Addr::toInt(p), 1, Ordering::Release);
};
fn ownedLifecycleWakeB(p: Addr<Byte>) -> Int [{ }] [{ }] {
    data = Addr::toInt(p);
    fd = load64Ord(data, Ordering::Acquire);
    bridge = load64Ord(data +% 8, Ordering::Acquire);
    closed = sysFcntl(fd, 1, 0) < 0;
    unlocked = ownedLifecycleTryLock(bridge);
    return store64Ord(data +% 16, if closed && unlocked { 1 } else { 0 - 1 }, Ordering::Release);
};
fn ownedLifecycleWaker(data: Int, tag: Int, wakeOp: fn(Addr<Byte>) -> Int) -> Waker [{ }] [{ }] {
    return Waker::fromRaw(RawWaker { data: Addr::fromInt(data), vtable: RawWakerVTable {
        tag: tag, cloneFn: ownedLifecycleNoop, wakeFn: wakeOp, wakeByRefFn: wakeOp, dropFn: ownedLifecycleNoop,
    } });
};

fn ownedLifecycleQueueDiscard() -> Bool [{ }] [{ }] ~ {
    opened = Memfd::create("owned-discard", false);
    if !(opened is Result::Ok) { return false; };
    fd = (opened as Result::Ok).value.intoRawFd();
    drops = Arc::new(AtomicInt::new(0));
    calls = Arc::new(AtomicInt::new(0));
    (fixture, future, task) = OwnedLifecycleFixture::new(OwnedLifecycleInput { id: 73, drops: drops.clone() },
        OwnedLifecycleWork::Unclaimed { fd: sharedFdNew(fd), calls: calls.clone() });
    let q: MpmcChannel<ClosureOnce<fn() -> Int>> = MpmcChannel::bounded(1);
    sent = q.send(task);
    if !(sent is SendResult::Sent) { return false; };
    hitsA = AtomicInt::new(0);
    wakeData = pageAlloc(4096);
    dFd = store64Ord(wakeData, fd, Ordering::Release);
    dBridge = store64Ord(wakeData +% 8, (*fixture.inner).state.rawAddr(), Ordering::Release);
    dReset = store64Ord(wakeData +% 16, 0, Ordering::Release);
    cxA = Context::fromWaker(ownedLifecycleWaker(hitsA.rawAddr(), 1, ownedLifecycleWakeA));
    cxB = Context::fromWaker(ownedLifecycleWaker(wakeData, 2, ownedLifecycleWakeB));
    pA = future.poll(&mut cxA) is Poll::Pending;
    pB = future.poll(&mut cxB) is Poll::Pending;
    t = Thread::spawn(move fn(self) -> Int ~ { return releaseOwnedBlockingValue(q); });
    j = t.join();
    wakePassed = load64Ord(wakeData +% 16, Ordering::Acquire) = 1;
    dData = pageFree(wakeData, 4096);
    r = future.poll(&mut cxA);
    if !(r is Poll::Ready) { return false; };
    res = (r as Poll::Ready).value;
    if !(res is Result::Err) { return false; };
    (input, err) = (res as Result::Err).error;
    id = input.id;
    dropped = releaseOwnedBlockingValue(input);
    pAgain = future.poll(&mut cxB) is Poll::Pending;
    return id = 73 && err is PoolError::Shutdown && pA && pB && pAgain
        && hitsA.load(Ordering::Acquire) = 0 && wakePassed
        && (*calls).load(Ordering::Acquire) = 0 && (*drops).load(Ordering::Acquire) = 1;
};

fn ownedLifecycleUnpolled() -> Bool [{ }] [{ }] ~ {
    drops = Arc::new(AtomicInt::new(0));
    (ready, fReady, taskReady) = OwnedLifecycleFixture::new(OwnedLifecycleInput { id: 74, drops: drops.clone() }, OwnedLifecycleWork::Plain);
    done = taskReady();
    before = (*drops).load(Ordering::Acquire) = 0;
    dReady = releaseOwnedBlockingValue(fReady);
    between = (*drops).load(Ordering::Acquire) = 1;
    (discarded, fDiscarded, taskDiscarded) = OwnedLifecycleFixture::new(OwnedLifecycleInput { id: 75, drops: drops.clone() }, OwnedLifecycleWork::Plain);
    dTask = releaseOwnedBlockingValue(taskDiscarded);
    onlyWork = (*drops).load(Ordering::Acquire) = 1;
    dDiscarded = releaseOwnedBlockingValue(fDiscarded);
    (early, fEarly, taskEarly) = OwnedLifecycleFixture::new(OwnedLifecycleInput { id: 76, drops: drops.clone() }, OwnedLifecycleWork::Plain);
    dEarly = releaseOwnedBlockingValue(taskEarly);
    dReject = early.reject();
    result = blockOn(fEarly);
    if !(result is Result::Err) { return false; };
    (input, err) = (result as Result::Err).error;
    id = input.id;
    dInput = releaseOwnedBlockingValue(input);
    (accepted, fAccepted, taskAccepted) = OwnedLifecycleFixture::new(OwnedLifecycleInput { id: 78, drops: drops.clone() }, OwnedLifecycleWork::Plain);
    dAccepted = releaseOwnedBlockingValue(taskAccepted);
    acceptedResult = blockOn(fAccepted);
    if !(acceptedResult is Result::Err) { return false; };
    (acceptedInput, shutdown) = (acceptedResult as Result::Err).error;
    acceptedId = acceptedInput.id;
    dAcceptedInput = releaseOwnedBlockingValue(acceptedInput);
    return before && between && onlyWork && id = 76 && err is PoolError::SpawnFailed
        && acceptedId = 78 && shutdown is PoolError::Shutdown && (*drops).load(Ordering::Acquire) = 4;
};

fn bufferedLifecycleRealRejection() -> Bool [{ }] [{ }] ~ {
    pool = FixedThreadPool::new(1, 1);
    dQueue = ownedBlockingCloseQueue(&mut pool);
    opened = Memfd::create("buffered-rejection", false);
    if opened is Result::Err { d = pool.shutdown(); return false; };
    fd = (opened as Result::Ok).value.intoRawFd();
    file = AsyncFile { sfd: sharedFdNew(fd) };
    with System {
        let buf: List<Byte, System> = [toByte(33)];
        addr = listByteSlicePtr(&buf, 0, 1);
        unpolled = asyncWriteAtBufOn(&pool, file.shareFd(), 0, buf, 0, 1);
        // Closing must not need to poll the rejected future to release its work.
        closed = blockOn(file.close());
        shut = pool.shutdown();
        if closed is Result::Err || shut is Result::Err || sysFcntl(fd, 1, 0) != 0 - 9 { return false; };
        rejected = blockOn(unpolled);
        if rejected.outcome is Result::Ok { return false; };
        err = (rejected.outcome as Result::Err).error;
        if err.kind != IoErrorKind::BrokenPipe || err.osCode != 0 { return false; };
        return listByteSlicePtr(&rejected.buffer, 0, 1) = addr
            && size(&rejected.buffer) = 1 && get(&rejected.buffer, 0) = toByte(33);
    };
};

fn ownedLifecycleChecks() -> Int [{ }] [{ }] ~ {
    if !bufferedLifecycleRealRejection() { return 8; };
    if !ownedLifecycleRetainedRejection() { return 1; };
    if !ownedLifecycleClaimWins() { return 2; };
    if !ownedLifecycleQueueDiscard() { return 3; };
    if !ownedLifecycleUnpolled() { return 4; };
    if !ownedLifecycleRealRejection() { return 5; };
    return 0;
};
