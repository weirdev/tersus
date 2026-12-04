# Native stack exec probe (Linux x86-64)

`stack-exec PATH [ARG ...]` replaces itself with a prepared executable using
`execve`. `PATH` is passed as `argv[0]`; no PATH search or shell fallback is
performed. The rest of `argv` and all of `envp` are forwarded as-is. The kernel
handles inherited descriptors and close-on-exec. Use a native executable if
there must be no interpreter anywhere in the chain.

The trampoline changes only the soft `RLIMIT_STACK`: unlimited if the hard
limit is unlimited, otherwise up to 65,532 KiB, clamped to the hard limit.
An already higher soft limit is not lowered. Launcher refusals are 64 (no
path), 125 (`prlimit64` read), 126 (`prlimit64` write), and 127 (`execve`
returned). After successful exec the target controls the exit status; it can
return those same numbers.

From `tersus/`, with the allocator proof fix and a built `tersus-exe` using
seeds that match the checkout's pins. The trampoline adds no runtime ABI
symbols.

```sh
out=$(mktemp -d)
tersus-exe --no-prelude build dev/stack-exec/stack-exec.tersus -o "$out/stack-exec"
python3 dev/stack-exec/test.py "$out/stack-exec"
```

The opt-in test uses Clang to build a C observer, plus `readelf`, `nm` and
`strace` (including syscall error injection). It requires an inherited
unlimited hard stack limit for the unlimited cases. The observer's libc is
not a dependency of the trampoline. This probe does not change production
callers, bootstrap seeds or CI.
