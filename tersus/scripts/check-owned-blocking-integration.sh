#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
compiler=$(realpath -- "${1:-$repo/tersus}")
cd "$repo"

run_checked() {
    local marker=$1 output
    shift
    output=$(timeout 360 "$compiler" --freestanding-checked "$@") || return
    printf '%s\n' "$output"
    [[ $output == "$marker"$'\n0' ]]
}

run_checked BLOCKING_OWNED_FREESTANDING_OK run tests/integration/blocking_owned_freestanding.tersus

# Keep private-state tests out of the installed API. The isolated stdlib uses
# the same production bodies and normal validation gate as the public test.
scratch=$(mktemp -d "${TMPDIR:-/tmp}/tersus-owned-blocking.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
cp -R lib/std "$scratch/std"
printf '%s\n' \
    'import std::pool::pool { FixedThreadPool };' \
    'fn ownedBlockingCloseQueue(pool: &mut FixedThreadPool) -> I64 writes(pool) [{ }] [{ }] ~ {' \
    '    d = pool.queue.close();' \
    '    joined = mem::replace(&mut pool.workers, []);' \
    '    return pool.queue.ctrlAddr();' \
    '};' > "$scratch/std/pool/ownedBlockingProbePool.tersus"
printf '%s\n' \
    'import std::sync::locks { Mutex };' \
    'fn ownedBlockingMutexAddr<T>(state: &Mutex<T>) -> I64 [{ }] [{ }] {' \
    '    return state.state.rawAddr();' \
    '};' > "$scratch/std/sync/ownedBlockingProbeMutex.tersus"
cp tests/integration/fixtures/owned_blocking_lifecycle.inc "$scratch/std/async/ownedBlockingLifecycle.tersus"
printf '%s\n' \
    'import std::async::ownedBlockingLifecycle { ownedLifecycleChecks };' \
    'rc = ownedLifecycleChecks();' \
    'if rc = 0 { "BLOCKING_OWNED_LIFECYCLE_OK\n".print(); };' \
    'return rc;' > "$scratch/main.tersus"
run_checked BLOCKING_OWNED_LIFECYCLE_OK --std-root "$scratch/std" run "$scratch/main.tersus"

if timeout 360 "$compiler" check - < tests/integration/fixtures/owned_blocking_unsupported.inc > "$scratch/rejected.log" 2>&1; then
    printf '%s\n' 'owned blocking accepted an unsupported pool' >&2
    exit 1
else
    rc=$?
fi
if [[ $rc != 1 ]] || ! grep -Eq 'expected .*DefaultIoPool, got .*SpawnPerTaskPool' "$scratch/rejected.log"; then
    cat "$scratch/rejected.log" >&2
    exit 1
fi
