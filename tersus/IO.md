# Synchronous IO (`std::io`)

`std::io` provides freestanding, verified byte-stream IO traits, error types, adapters, and locked console handles with zero libc dependencies.

## Errors

- `IoErrorKind`: `NotFound`, `PermissionDenied`, `AlreadyExists`, `WouldBlock`, `InvalidInput`, `Interrupted`, `BrokenPipe`, `UnexpectedEof`, `WriteZero`, `IsADirectory`, `NotADirectory`, `DirectoryNotEmpty`, `OutOfSpace`, `Other`.
- `IoError { pub kind: IoErrorKind, pub osCode: Int }`: implements `Clone`, `Copy`, `Eq`, and `Format`; construct with `IoError::new(kind)` or `IoError::fromErrno(raw)`.

## Traits

- `Read`:
  - Required: `Read::read(&mut self, dst: &mut List<Byte>, maxBytes: Int) -> Result<Int, IoError>`: appends `0..=maxBytes` bytes to `dst` and proves `size(*dst) >= old(size(*dst))` and `size(*dst) <= old(size(*dst)) + maxBytes`.
  - Default methods (marked `~`): `readAll(self: &mut Self, limit: Int) -> Result<List<Byte>, IoError>` (reads up to `limit` bytes, proving `size(out) <= limit`) and `readExact(self: &mut Self, dst: &mut List<Byte>, n: Int) -> Result<Int, IoError>` (`UnexpectedEof` on short stream, proving `size(*dst) = old(size(*dst)) + n` on `Ok`).
- `Write`:
  - Required: `Write::write<'a>(&mut self, src: Slice<'a, Byte>) -> Result<Int, IoError>` and `Write::flush(&mut self) -> Result<Int, IoError>`: writes `0..=src.len` bytes directly from the borrowed `Slice<'a, Byte>` (using `std::core::storage::sliceBytePtr` for zero-copy syscall-backed writers with no staging buffer).
  - Default methods (marked `~`): `writeAll<'a>(self: &mut Self, src: Slice<'a, Byte>) -> Result<Int, IoError>` (`WriteZero` on `Ok(0)`, proving `value = src.len` on `Ok`), `writeSlice<'a>(self: &mut Self, s: Slice<'a, Byte>)`, `writeStrView<'a>(self: &mut Self, s: Str<'a>)`, and `writeStr(self: &mut Self, s: &String)`. `Cursor` and `BufWriter<W>` override `writeSlice` and `writeStrView` for direct/buffered fast paths.
- `Seek::seek(&mut self, pos: SeekFrom) -> Result<Int, IoError>`: seeks with `SeekFrom::{Start, Current, End}`.

Required trait declarations carry no `~`; syscall-backed implementations, default loop methods, and free delegating helpers are openly `~`.

## Helpers & Adapters

- Free helpers delegating to the `Read`/`Write` trait methods: `readAll<R: Read>(r, limit)`, `readExact<R: Read>(r, dst, n)`, `writeAll<'a, W: Write>(w, src: Slice<'a, Byte>)`, `writeSlice`, `writeStrView`, `writeStr`.
- `copy<R: Read, W: Write>(src, dst, limit)` (copies up to `limit` bytes)
- `Cursor`: in-memory `Read` + `Write` + `Seek` over `List<Byte>`
- `BufReader<R: Read>`: buffered `Read`, `readUntil(delim, out, limit)`, `readLine(limit)`
- `BufWriter<W: Write>`: buffered `Write` with explicit `flush()` and checked `intoInner(self) -> Result<W, (W, IoError)>` (callers flush or call `intoInner` before dropping so buffered bytes and flush errors are handled explicitly).
- `Stdin`, `Stdout`, `Stderr` (`stdin()`, `stdout()`, `stderr()`): zero-copy console handles backed by locked `std::sys::console::{rtReadStdinRange, rtWriteStdoutRange, rtWriteStderrRange}` and `std::core::storage::listByteFillFrom` (`Addr::fillRaw`) so output and input stay ordered with `print` and `String::readLine`.

# Synchronous Filesystem (`std::fs`)

`std::fs` builds on `std::io` and `std::sys::linux` with by-value `Str<'a>` path/text parameters, per-call NUL-terminated path buffers (rejecting interior NULs and paths > 4095 bytes), and `O_CLOEXEC` on every `openat`.

## Handles

- **Affine `File`**: closes its fd automatically on `Drop` (calling `close(2)` once without `EINTR` retry) or explicitly via `File::close(self) -> Result<Int, IoError>` (destructuring `self` to suppress `Drop` and return any `close(2)` error). Implements `Read`, `Write`, `Seek`, plus `readAt`, `writeAt`, `syncAll`, `syncData`, `setLen`, `metadata`, and `intoChecked`.
- **Linear `CheckedFile`**: `linear struct CheckedFile` wrapping `File` (via `file.intoChecked()` / `CheckedFile::fromFile(file)`); compile-time linear checking guarantees every handle is consumed via `close(self)`, `syncAndClose(self)`, or `intoFile(self)`.
- **`OpenOptions`**: builder for `read`, `write`, `append`, `truncate`, `create`, `createNew`, `mode`, `open(path: Str)`.

## Metadata, Directories & Hardened Helpers

- `FileType`, `Metadata` (32-bit masked `st_mode`, `size`, `mtimeSec`), `DirEntry`, `metadata`, `symlinkMetadata`, `exists`, `readDir` (uses `newfstatat(..., AT_SYMLINK_NOFOLLOW)` so symlinks and dangling symlinks report `FileType::Symlink`).
- One-shot helpers: `read(path, limit)`, `readToString(path, limit)`, `write`, `writeSlice`, `writeStr`, `rename`, `removeFile`, `symlink`, `createDir`, `createDirAll`, `removeDir`.
- `writeAtomic(path, data, mode)` / `writeAtomicSlice(path, data, mode)`: atomic temp-file sequence word (`slotFsTmpSeq`) + `O_CREAT|O_EXCL|O_CLOEXEC` retry, `fchmod`, `writeAll`/`writeSlice`, `fsync`, `close`, `renameat` (replacing symlinks without following them), and parent-directory `fsync`.
- `removeDirAll(path)` / `removeDirAllBounded(path, maxDepth)`: non-following (`O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC` + `AT_SYMLINK_NOFOLLOW`), re-scanning after unlinks, bounded recursion depth (default 256).

# Asynchronous IO & Filesystem (`std::async::io`, `std::async::fs`)

## `std::async::io`

- Poll-based `trait AsyncRead` (`pollRead(self: &mut Self, cx: &mut Context, dst: &mut List<Byte>, maxBytes: Int)`) and `trait AsyncWrite` (`pollWrite<'a>(self: &mut Self, cx: &mut Context, src: Slice<'a, Byte>)`, `pollFlush`), with unconditional growth bounds on `pollRead` matching `std::io::Read`.
- Adapters: `AsyncCursor`, `AsyncBufReader<R: AsyncRead>`, `AsyncBufWriter<W: AsyncWrite>` (explicit `flushAsync` / `intoInner`, lifetime-annotated `getRef<'a>` / `getMut<'a>` `from self`).
- Owned-stream `Future` combinators: `readChunkAsync`, `readExactAsync` (`UnexpectedEof`), `readAllAsync(r, limit)` (proves `size(out) <= limit`), `writeAllAsync`, `writeStrAsync`, `flushAsync`, `copyAsync(src, dst, limit)`.

## `std::async::fs`

- **`SharedFd` (3-rule ABA-safe close)**:
  1. Every worker syscall holds a counted `SharedFd` ref for the entire duration of the syscall.
  2. `sysClose(fd)` runs only once no other worker holds a ref (last decrement or `refs == 1` in `AsyncCloseFuture`).
  3. A failed `sysClose` marks `closed = 1` and is never retried.
- **Positioned `AsyncFile`**: non-`Clone`, safe for concurrent `readAt`/`writeAt` via `join2`. These operations return `AsyncIoFuture<V>` and support the default `ioThreadPool()` or an explicit `*On<P: ThreadPool>` helper. The future does not borrow the pool.
- **Positioned I/O with a reusable buffer**: `readAtBuf` and `writeAtBuf` return a `BufferedIoFuture`. Its output, `BufferedIoResult`, has a `buffer: List<Byte>` and an `outcome: Result<Int, IoError>`. A read appends the bytes transferred and preserves the initialized prefix, including after growth. If the request fits the spare capacity, the read keeps the allocation. EOF is `Ok(0)`; an error appends nothing. A write borrows the requested slice, returns the buffer unchanged, and reports the count actually written. A short transfer is success, not an all-or-nothing write.
  - Scheduling failure returns the original buffer. An unpolled future does not keep the file open after the worker finishes or the pool rejects or discards the job. Dropping the future does not recover the buffer or interrupt a running syscall.
  - The default methods use `ioThreadPool()`. `asyncReadAtBufOn` and `asyncWriteAtBufOn` take `&FixedThreadPool`; `asyncReadAtBufOnInline` and `asyncWriteAtBufOnInline` take `&InlinePool`. Other `ThreadPool` implementations are not accepted by these buffered paths. Use a `List<Byte, System>` so the worker can access and release the buffer independently of the submitting allocator context.
- **Cancellable `AsyncFile::close(self) -> AsyncCloseFuture`**: waits for in-flight workers (`refs == 1`) via `SharedFd`'s `Mutex<SharedFdCloseState>` (`WaitQueue`), then runs `sysClose` on the pool; if cancelled (`Drop`), releases the final `SharedFd` ref so the last worker (or `Drop`) still closes the fd without leaking.
- **`AsyncFileStream`**: sequential `AsyncRead` + `AsyncWrite` over `AsyncFile`; advances `offset` only on `Poll::Ready(Ok(n))`, preserves leftover bytes if re-polled with a smaller `maxBytes`, uses `write(2)` in `appendMode`, and offers `seekEndAsync`.
- **One-shot helpers** (default pool + `*On`): `read`, `readToString`, `write`, `writeString`, `writeAtomic`, `rename`, `removeFile`, `createDir`, `createDirAll`, `removeDir`, `removeDirAll`, `removeDirAllBounded`, `readDir`, `metadata`, `symlinkMetadata`, `exists`.
