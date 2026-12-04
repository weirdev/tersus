# Native seed handoff probe (Linux x86-64)

`seed-verify SHA256 PATH` retains the existing verifier interface.
`seed-verify SHA256 PATH --snapshot` instead reads a nonempty local seed (up to
96 MiB) through one opened descriptor into private anonymous memory. It uses
`std::sys::sha256` to check that buffer against the trusted lowercase digest and
writes the **same bytes** to stdout only after a match. Exit 0 means complete
output, 1 means a pin mismatch, and 2 means invalid input or an I/O failure.
The caller must discard the entire output on any nonzero exit, signal or timeout,
including a partial write on output failure.

The caller owns staging and Clang. Create a fresh mode-0700 directory, create
`tersus.ll` exclusively there, send verifier stdout directly to its descriptor,
and wait for a successful exit and close before invoking declared Clang with
`-c tersus.ll` from that directory. Make the staged input read-only and keep the
staging directory private until Clang finishes; never reopen the seed path for
compilation. Remove the staged file on all outcomes. This trusts the caller and
processes with the caller's credentials; file mode is not sealing against a
same-UID writer. The fixed basename preserves the LLVM module filename used by
the host seed build. This interface does not choose pins, acquire seeds, or
publish anything, and does not change the production host path.

For the dev-only object probe, run `seed-verify SHA256 ABS_SEED --snapshot
/absolute/clang` **from a fresh caller-owned mode-0700 directory**. It stages
`tersus.ll` exclusively after the digest matches, closes all its input and
staging descriptors, then uses `sysSpawnWait` to run declared Clang with the
fixed seed compile flags. The caller supplies a trusted executable, environment,
and working directory; the probe does not search `PATH` or verify the compiler's
identity. The caller also controls any inherited descriptors. The probe reserves
both names exclusively: a collision refuses without changing the incumbent.
A successful run leaves only a private, nonempty `seed.o`. That check is not an
ELF audit or a publication gate. A digest or staging failure does not run Clang.
A compiler failure or signal removes the owned names and returns the child
status (or `128 + signal`); cleanup trouble instead returns 2. On any nonzero
exit, the caller discards the whole private directory. The parent must stay
alive to reap the compiler; if the parent is cancelled, the caller stops the
process group before discarding the directory.

To build a private executable instead of just one object, run from a fresh
caller-owned mode-0700 directory:

```sh
/absolute/seed-verify "$seed_sha" /absolute/seed.ll --link-seed \
  "$runtime_sha" /absolute/runtime.ll "$entry_sha" /absolute/entry.ll /usr/bin/clang
```

Supply the fast freestanding entry shim from `Native.hs` to reproduce P0, or a
checked shim with its own trusted digest. The probe checks all three inputs
before staging any of them. It reserves `seed.elf` and the fixed intermediate
names exclusively, compiles `tersus.ll`, `runtime.ll`, and `tersus_entry.ll`,
then links their objects in that order with `-nostdlib -static`. It leaves only
`seed.elf` on success. Compiler failure or a signal to Clang is reaped and
cleans up the names the probe owns; preexisting files are left alone. The same
caller, compiler, environment, and cancellation rules above apply. This path
neither selects pins nor audits or publishes the executable. Clang can invoke
its configured linker by absolute path, even with no tools on `PATH`.

Build the probe through the normal compiler checks, using locally pinned seeds:

```sh
tersus-exe --no-prelude --freestanding-checked build dev/seed-verify.tersus -o /private/seed-verify
python3 -B dev/test-seed-object.py /private/seed-verify /usr/bin/clang
```

The opt-in regression requires `strace` and `readelf`. It generates its own
small LLVM inputs and does not need the pinned P0 fixture or cancellation audit.
