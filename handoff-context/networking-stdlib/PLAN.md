# Networking standard library plan

Build blocking TCP and UDP first, then nonblocking variants. Share public address types, errno semantics, and byte-transfer contracts. Target freestanding Linux x86-64 first; no libc or public runtime is required for numeric addresses. DNS, TLS, HTTP, Unix-domain sockets, multicast, portable backends, and a general task scheduler are separate work.

## 1. Numeric addresses and blocking TCP

`Ipv4Addr`, `Ipv6Addr`, `IpAddr`, and `SocketAddr` are values, not operations. Use `U16` ports in host order, and a `U32` numeric scope ID for IPv6 (`0` means unspecified). Provide numeric parse and canonical formatting, bracket IPv6 endpoints, and reject malformed input rather than rounding or invoking a resolver. Binding port `0` asks the kernel for a port; `localAddr()` reports it. IPv6 sockets are explicitly IPv6-only in the first backend.

- `TcpListener::bind` binds and listens; `accept` returns an owned `TcpStream` and its peer address. `TcpStream::connect` takes one numeric `SocketAddr`. Do not implicitly race or iterate addresses.
- `TcpStream` implements the existing `Read` and `Write` traits. Reads append at most the supplied limit and preserve the original prefix. Zero with a positive limit is EOF; a zero limit is a no-op. Writes may be short; a successful write means the local kernel accepted those bytes, not that the peer received them. A plain socket has no user-space buffer to flush.
- `shutdownWrite` sends a half-close without closing the read side. A bounded loopback example sends a request, half-closes, drains to EOF on the server, and reads the reply on the client.
- Descriptors are affine, never copied or cloned by the public API. Acquire with close-on-exec atomically. Drop closes once; explicit close consumes the handle on every result. Never retry Linux `close` after `EINTR`. Suppress `SIGPIPE` per send, not with a process-global signal handler.
- Socket calls return the existing `IoError`. Classify network-specific errno values with `socketErrorKind` in `std::net`; leave shared `std::io` mapping and bootstrap outputs unchanged.

## 2. Blocking UDP

`UdpSocket` binds, reports its local address, and provides `sendTo` and `recvFrom`. It does not implement byte-stream traits. Each successful send accounts for one whole datagram, including an empty one. Each successful receive consumes exactly one datagram and reports sender, bytes copied, and truncation. An empty datagram is a message, not EOF. A zero-capacity receive still consumes a datagram and is truncated only when the datagram was nonempty. The discarded tail cannot appear in the next receive.

Keep byte order and Linux ABI marshalling behind the socket layer. Verify family, length, and initialized byte count before publishing a receive; wire length is not copied length. Mutate address scratch storage only with exclusive access. Validate bounds in contracts rather than making the caller recheck successful counts. No proof here asserts peer delivery or progress.

## 3. Readiness driver and async TCP

Keep async types separate under the planned `std::async::net` surface. Their descriptors are always nonblocking, including accepted fds. Local setup and control are direct calls; peer-dependent work is lazy. Keep socket waits out of the blocking I/O pool. The existing `blockOn` parks on a waker: the internal readiness driver should wake tasks, not poll application futures or retain pointers to futures or data buffers.

- Start with one interest per descriptor. Try the nonblocking operation; on `WouldBlock`, register or refresh the interest and recheck readiness before returning `Pending`. Bound work within a poll. Readiness only means try again, not that the operation succeeded.
- Use level-triggered `epoll` one-shot registrations. Use a fresh generation on every arm so stale events cannot affect the new waiter. Retire registrations before descriptor close; move wakers out of locks before invoking or dropping them. Handle terminal driver errors by waking affected waiters rather than leaving them parked. An already-detached waker may produce one late wake.
- For connect, start only on first poll. After `EINPROGRESS`, check readiness before reading `SO_ERROR` to determine completion. Do not issue a second `connect`. For read, hangup is a reason to poll, not proof of EOF while there are queued bytes.
- Integrate lazy default ownership and teardown only after resolving worker self-join and stating the supported waker contract. A separate explicit-owner driver does not satisfy the default-runtime requirement.
- Prototype borrowed operation futures under `blockOn` and `timeout` before fixing the public signatures. An owned operation lease may preserve cancellation and handle reuse without a borrowed future, but does not automatically enforce a static rule against closing while active. Decide and test that rule explicitly. Consuming combinators and borrowing operations must not quietly share different cancellation promises.
- First endpoint acceptance test: an idle `accept` times out; the same listener can immediately accept a new connection. Also test concurrent timer progress, wake-before-park, stale events after fd reuse, terminal errors, and data queued before hangup.

## 4. Duplex TCP and async UDP

Start with serialized operations on a whole stream. Add owning read/write halves for full duplex: one owner per direction, independent interests, last owner closes, and explicit write-side shutdown sends FIN. Check that cancelling one direction neither closes nor stalls the other. Then port UDP without losing message boundaries, truncation, empty messages, or zero-capacity receive semantics. Test many idle sockets with a shared driver; do not introduce a worker per socket.

Timeouts are not transactional. A pending single operation must not report uncommitted bytes, but a multi-poll write can send a prefix before timing out. Repeating the whole write can duplicate that prefix. Treat DNS as explicit lookup policy after numeric networking works; a hosted resolver can offload blocking name lookup, but freestanding sockets must not acquire a libc dependency.

## Verification

Use ephemeral loopback ports, numeric addresses, and deterministic barriers or fault injection for races. Run checked and ordinary freestanding paths and verify descriptor counts and driver teardown separately from allocator checks. Keep compiler seeds and budgets unchanged unless an intentional compiler change independently justifies them. See [CONTEXT.md](CONTEXT.md) for the preserved revisions, evidence, and unresolved gates.
