# Synchronous IO (`std::io`)

`std::io` provides freestanding, verified byte-stream IO traits, error types, adapters, and locked console handles with zero libc dependencies.

## Errors

- `IoErrorKind`: `NotFound`, `PermissionDenied`, `AlreadyExists`, `WouldBlock`, `InvalidInput`, `Interrupted`, `BrokenPipe`, `UnexpectedEof`, `WriteZero`, `IsADirectory`, `NotADirectory`, `DirectoryNotEmpty`, `OutOfSpace`, `Other`.
- `IoError { pub kind: IoErrorKind, pub osCode: Int }`: implements `Clone`, `Copy`, `Eq`, and `Format`; construct with `IoError::new(kind)` or `IoError::fromErrno(raw)`.

## Traits

- `Read::read(&mut self, dst: &mut List<Byte>, maxBytes: Int) -> Result<Int, IoError>`: appends `0..=maxBytes` bytes to `dst` and proves `size(*dst) >= old(size(*dst))` and `size(*dst) <= old(size(*dst)) + maxBytes`.
- `Write::write(&mut self, src: &List<Byte>, off: Int, len: Int) -> Result<Int, IoError>` and `Write::flush(&mut self) -> Result<Int, IoError>`: writes `0..=len` bytes from `src[off..off+len]`.
- `Seek::seek(&mut self, pos: SeekFrom) -> Result<Int, IoError>`: seeks with `SeekFrom::{Start, Current, End}`.

Trait declarations carry no `~`; syscall-backed implementations and generic loop helpers are openly `~`.

## Helpers & Adapters

- `readAll<R: Read>(r, limit)` (reads up to `limit` bytes)
- `readExact<R: Read>(r, dst, n)` (`UnexpectedEof` on short stream)
- `writeAll<W: Write>(w, src)`, `writeSliceAll`, `writeStr` (`WriteZero` on `Ok(0)`)
- `copy<R: Read, W: Write>(src, dst, limit)` (copies up to `limit` bytes)
- `Cursor`: in-memory `Read` + `Write` + `Seek` over `List<Byte>`
- `BufReader<R: Read>`: buffered `Read`, `readUntil(delim, out, limit)`, `readLine(limit)`
- `BufWriter<W: Write>`: buffered `Write` with explicit `flush()` and checked `intoInner(self) -> Result<W, (W, IoError)>` (callers flush or call `intoInner` before dropping so buffered bytes and flush errors are handled explicitly).
- `Stdin`, `Stdout`, `Stderr` (`stdin()`, `stdout()`, `stderr()`): zero-copy console handles backed by locked `std::sys::console::{rtReadStdinRange, rtWriteStdoutRange, rtWriteStderrRange}` and `std::core::storage::listByteFillFrom` (`Addr::fillRaw`) so output and input stay ordered with `print` and `String::readLine`.
