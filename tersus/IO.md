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

# Synchronous Filesystem (`std::fs`)

`std::fs` builds on `std::io` and `std::sys::linux` with per-call NUL-terminated path buffers (rejecting interior NULs and paths > 4095 bytes) and `O_CLOEXEC` on every `openat`.

## Handles

- **Affine `File`**: closes its fd automatically on `Drop` (calling `close(2)` once without `EINTR` retry) or explicitly via `File::close(self) -> Result<Int, IoError>` (destructuring `self` to suppress `Drop` and return any `close(2)` error). Implements `Read`, `Write`, `Seek`, plus `readAt`, `writeAt`, `syncAll`, `syncData`, `setLen`, `metadata`, and `intoChecked`.
- **Linear `CheckedFile`**: `linear struct CheckedFile` wrapping `File` (via `file.intoChecked()` / `CheckedFile::fromFile(file)`); compile-time linear checking guarantees every handle is consumed via `close(self)`, `syncAndClose(self)`, or `intoFile(self)`.
- **`OpenOptions`**: builder for `read`, `write`, `append`, `truncate`, `create`, `createNew`, `mode`, `open`.

## Metadata, Directories & Hardened Helpers

- `FileType`, `Metadata` (32-bit masked `st_mode`, `size`, `mtimeSec`), `DirEntry`, `metadata`, `symlinkMetadata`, `exists`, `readDir` (uses `newfstatat(..., AT_SYMLINK_NOFOLLOW)` so symlinks and dangling symlinks report `FileType::Symlink`).
- One-shot helpers: `read(path, limit)`, `readToString(path, limit)`, `write`, `writeString`, `rename`, `removeFile`, `symlink`, `createDir`, `createDirAll`, `removeDir`.
- `writeAtomic(path, data, mode)`: atomic temp-file sequence word (`slotFsTmpSeq`) + `O_CREAT|O_EXCL|O_CLOEXEC` retry, `fchmod`, `writeAll`, `fsync`, `close`, `renameat` (replacing symlinks without following them), and parent-directory `fsync`.
- `removeDirAll(path)` / `removeDirAllBounded(path, maxDepth)`: non-following (`O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC` + `AT_SYMLINK_NOFOLLOW`), re-scanning after unlinks, bounded recursion depth (default 256).
