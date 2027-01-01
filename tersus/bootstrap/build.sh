#!/usr/bin/env sh
# Cold-build the freestanding native `tersus` compiler binary from the 2 pinned LLVM IR seeds (`tersus.ll` + `runtime.ll`) + clang.
# Zero Haskell, zero Python, zero libc/CRT.
set -eu

HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
CLANG=${TERSUS_CLANG:-clang}
case "$CLANG" in
    /*) ;;
    */*) CLANG="$PWD/$CLANG" ;;
esac
OUT=${1:-"$HERE/../tersus"}
case "$OUT" in
    /*) OUT_ABS="$OUT" ;;
    *) OUT_ABS="$PWD/$OUT" ;;
esac
TERSUS_SEED=${TERSUS_SEED_FILE:-"$HERE/tersus.ll"}
RUNTIME_SEED=${TERSUS_RUNTIME_SEED_FILE:-"$HERE/runtime.ll"}

verify_pin() {
    pin_file="$1"
    seed_file="$2"
    label="$3"
    if [ ! -f "$seed_file" ]; then
        echo "error: missing $label seed: $seed_file" >&2
        exit 1
    fi
    expected=$(awk '{print $1; exit}' "$pin_file")
    actual=$(sha256sum "$seed_file" | awk '{print $1}')
    if [ "$expected" != "$actual" ]; then
        echo "error: SHA-256 mismatch for $label seed: expected $expected, got $actual" >&2
        exit 1
    fi
}

verify_pin "$HERE/tersus.sha256" "$TERSUS_SEED" "tersus"
verify_pin "$HERE/runtime.sha256" "$RUNTIME_SEED" "runtime"

JOBS=${TERSUS_CLANG_JOBS:-}
if [ -z "$JOBS" ]; then
    JOBS=$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)
fi
if [ "$JOBS" -gt 16 ] 2>/dev/null; then
    JOBS=16
elif [ "$JOBS" -lt 1 ] 2>/dev/null; then
    JOBS=1
fi

TMP=$(mktemp -d "${TMPDIR:-/tmp}/tersus-boot.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

mkdir -p "$(dirname -- "$OUT")"

PROFILE_BUILD=0
PROFILE_CFLAGS=""
if [ "${TERSUS_PROFILE_BUILD:-0}" = "1" ] || [ "${TERSUS_PROFILE_BUILD:-0}" = "true" ]; then
    PROFILE_BUILD=1
    PROFILE_CFLAGS="-g1"
fi

if [ "$PROFILE_BUILD" -eq 1 ]; then
    awk '$0 == "attributes #0 = { nounwind }" { print "attributes #0 = { nounwind \"frame-pointer\"=\"all\" }"; next } { print }' "$RUNTIME_SEED" > "$TMP/runtime_prof.ll"
    RUNTIME_INPUT="$TMP/runtime_prof.ll"
else
    RUNTIME_INPUT="$RUNTIME_SEED"
fi

BOOT_OBJ_CACHE=""
if [ -n "${TERSUS_CACHE_DIR:-}" ]; then
    case "$TERSUS_CACHE_DIR" in
        /*) _CD_ABS="$TERSUS_CACHE_DIR" ;;
        *) _CD_ABS="$PWD/$TERSUS_CACHE_DIR" ;;
    esac
    BOOT_OBJ_CACHE="$_CD_ABS/boot-obj"
    mkdir -p "$BOOT_OBJ_CACHE"
    if [ -z "${TERSUS_THINLTO_CACHE_DIR:-}" ]; then
        TERSUS_THINLTO_CACHE_DIR="$_CD_ABS/boot-thinlto"
    fi
fi

compile_cached_obj() {
    src_ll="$1"
    out_obj="$2"
    label="$3"
    if [ -n "$BOOT_OBJ_CACHE" ]; then
        if c_ver=$("$CLANG" --version 2>&1) && [ -n "$c_ver" ]; then
            c_bin=$(command -v -- "$CLANG" 2>/dev/null || printf '%s' "$CLANG")
            c_wrap=""
            if [ -f "$c_bin" ]; then
                c_sz=$(wc -c < "$c_bin" 2>/dev/null | tr -d ' ' || echo 0)
                if [ "${c_sz:-0}" -gt 0 ] && [ "${c_sz:-0}" -le 1048576 ] 2>/dev/null; then
                    c_wrap=$(sha256sum "$c_bin" | awk '{print $1}')
                fi
            fi
            key=$(printf 'boot-obj-v2\n%s\n%s\n%s\n%s\n%s\n%s\n%s\n%s\n' \
                "$label" "$PROFILE_BUILD" "$PROFILE_CFLAGS" "$CLANG" "$c_bin" "$c_wrap" "$c_ver" \
                "$(sha256sum "$src_ll" | awk '{print $1}')" | sha256sum | awk '{print substr($1,1,16)}')
            cached="$BOOT_OBJ_CACHE/${label}-${key}.o"
            cached_sha="$BOOT_OBJ_CACHE/${label}-${key}.sha256"
            if [ -f "$cached" ] && [ -f "$cached_sha" ]; then
                exp_sha=$(awk '{print $1; exit}' "$cached_sha")
                act_sha=$(sha256sum "$cached" | awk '{print $1}')
                if [ -n "$exp_sha" ] && [ "$exp_sha" = "$act_sha" ]; then
                    cp "$cached" "$out_obj"
                    return 0
                fi
            fi
            "$CLANG" -O2 $PROFILE_CFLAGS -ffreestanding -fno-builtin -Wno-override-module -c "$src_ll" -o "$out_obj"
            out_sha=$(sha256sum "$out_obj" | awk '{print $1}')
            if cp "$out_obj" "$cached.tmp.$$" 2>/dev/null && mv -f "$cached.tmp.$$" "$cached" 2>/dev/null; then
                printf '%s\n' "$out_sha" > "$cached_sha.tmp.$$" 2>/dev/null && mv -f "$cached_sha.tmp.$$" "$cached_sha" 2>/dev/null || rm -f "$cached_sha.tmp.$$" 2>/dev/null || true
            else
                rm -f "$cached.tmp.$$" 2>/dev/null || true
            fi
            return 0
        fi
    fi
    "$CLANG" -O2 $PROFILE_CFLAGS -ffreestanding -fno-builtin -Wno-override-module -c "$src_ll" -o "$out_obj"
}

if [ "$JOBS" -le 1 ]; then
    if [ "$PROFILE_BUILD" -eq 1 ]; then
        awk '$0 == "attributes #0 = { nounwind }" { print "attributes #0 = { nounwind \"frame-pointer\"=\"all\" }"; next } { print }' "$TERSUS_SEED" > "$TMP/tersus_prof.ll"
        TERSUS_INPUT="$TMP/tersus_prof.ll"
    else
        TERSUS_INPUT="$TERSUS_SEED"
    fi
    compile_cached_obj "$RUNTIME_INPUT" "$TMP/runtime.o" "runtime"
    compile_cached_obj "$HERE/entry_fast.ll" "$TMP/entry.o" "entry"
    "$CLANG" -O2 $PROFILE_CFLAGS -ffreestanding -fno-builtin -Wno-override-module -c "$TERSUS_INPUT" -o "$TMP/tersus.o"
    "$CLANG" -nostdlib -static -o "$OUT.tmp.$$" "$TMP/tersus.o" "$TMP/runtime.o" "$TMP/entry.o"
else
    # Compile runtime and entry in the background while splitting tersus.ll into $CHUNKS balanced chunks.
    compile_cached_obj "$RUNTIME_INPUT" "$TMP/runtime.o" "runtime" &
    p_rt=$!
    compile_cached_obj "$HERE/entry_fast.ll" "$TMP/entry.o" "entry" &
    p_en=$!

    use_thinlto=0
    if "$CLANG" -fuse-ld=lld -Wl,--version >/dev/null 2>&1; then
        use_thinlto=1
    fi

    # With ThinLTO, 3x chunks per core (capped at 16) with LPT ordering eliminates tail-straggler
    # threads in ld.lld without duplicating bitcode memory on the non-LTO fallback path.
    if [ "$use_thinlto" -eq 1 ]; then
        CHUNKS=$(( JOBS * 3 ))
        if [ "$CHUNKS" -lt 8 ]; then CHUNKS=8; fi
        if [ "$CHUNKS" -gt 16 ]; then CHUNKS=16; fi
    else
        CHUNKS="$JOBS"
    fi

    mkdir -p "$TMP/chunks"
    # Two-pass streaming awk split keyed off mir/emit's `; @tersus-hdr-*` and `; @tersus-fn` markers with LPT chunking.
    awk -v outdir="$TMP/chunks" -v N="$CHUNKS" -v prof="$PROFILE_BUILD" '
        FNR == NR {
            if ($0 == "; @tersus-hdr-begin") { in_hdr = 1; next }
            if ($0 == "; @tersus-hdr-end") { in_hdr = 0; next }
            if (in_hdr) { next }
            if (index($0, "; @tersus-fn ") == 1) {
                in_fn = 1
                nfuncs++
                decl = substr($0, 14)
                sub(/^declare internal /, "declare hidden ", decl)
                decls[nfuncs] = decl
                lines_of[nfuncs] = 0
                next
            }
            if ($0 == "; @tersus-fn-end") { in_fn = 0; next }
            if (in_fn) { lines_of[nfuncs]++ }
            next
        }
        FNR == 1 {
            if (nfuncs > 0 && nfuncs < N) N = nfuncs
            for (i = 1; i <= nfuncs; i++) ord[i] = i
            for (gap = int(nfuncs / 2); gap > 0; gap = int(gap / 2)) {
                for (i = gap + 1; i <= nfuncs; i++) {
                    v = ord[i]; vl = lines_of[v]; vd = decls[v]; j = i
                    while (j > gap && (lines_of[ord[j - gap]] < vl || (lines_of[ord[j - gap]] == vl && decls[ord[j - gap]] > vd))) {
                        ord[j] = ord[j - gap]
                        j -= gap
                    }
                    ord[j] = v
                }
            }
            for (c = 0; c < N; c++) {
                chunk_lines[c] = 0
                cf[c] = sprintf("%s/chunk_%02d.ll", outdir, c)
            }
            for (u = 0; u < 3; u++) unit_lines[u] = 0
            for (i = 1; i <= nfuncs; i++) {
                d = decls[i]
                if (index(d, "@\"f1_") > 0 || index(d, "@f1_") > 0 || index(d, "@__tersus_unit_frontend") > 0 || index(d, "@__tersus_unit_f0_") > 0) u = 1
                else if (index(d, "@\"e1_") > 0 || index(d, "@e1_") > 0 || index(d, "@__tersus_unit_emitter") > 0 || index(d, "@__tersus_unit_e0_") > 0) u = 2
                else u = 0
                fn_unit[i] = u
                unit_lines[u] += lines_of[i]
            }
            tot_u = unit_lines[0] + unit_lines[1] + unit_lines[2]
            unit_split = (N >= 6 && unit_lines[0] > 0 && unit_lines[1] > 0 && unit_lines[2] > 0)
            if (unit_split) {
                uc0 = int((N * unit_lines[0]) / tot_u + 0.5); if (uc0 < 1) uc0 = 1
                uc1 = int((N * unit_lines[1]) / tot_u + 0.5); if (uc1 < 1) uc1 = 1
                while (uc0 + uc1 > N - 1) {
                    if (uc1 > uc0) uc1--; else uc0--
                }
                uc2 = N - uc0 - uc1
                ustart[0] = 0; uend[0] = uc0
                ustart[1] = uc0; uend[1] = uc0 + uc1
                ustart[2] = uc0 + uc1; uend[2] = N
            } else {
                for (u = 0; u < 3; u++) { ustart[u] = 0; uend[u] = N }
            }
            for (u = 0; u < 3; u++) {
                for (c = ustart[u]; c < uend[u]; c++) chunk_unit[c] = u
            }
            for (k = 1; k <= nfuncs; k++) {
                i = ord[k]
                u = fn_unit[i]
                best = ustart[u]
                for (c = ustart[u] + 1; c < uend[u]; c++) if (chunk_lines[c] < chunk_lines[best]) best = c
                fn_chunk[i] = best
                chunk_lines[best] += lines_of[i]
            }
            for (c = 0; c < N; c++) {
                cu = chunk_unit[c]
                for (i = 1; i <= nfuncs; i++) {
                    if (fn_chunk[i] != c && decls[i] != "") {
                        if (!unit_split || fn_unit[i] == cu || (cu == 0 && index(decls[i], "@__tersus_unit_") > 0)) {
                            printf "%s\n", decls[i] > cf[c]
                        }
                    }
                }
                printf "\n" > cf[c]
            }
            cur_fn = 0
            in_hdr = 0
            in_fn = 0
        }
        $0 == "; @tersus-hdr-begin" { in_hdr = 1; next }
        $0 == "; @tersus-hdr-end" { in_hdr = 0; next }
        in_hdr {
            line = $0
            if (prof == 1 && line == "attributes #0 = { nounwind }") {
                line = "attributes #0 = { nounwind \"frame-pointer\"=\"all\" }"
            }
            if (unit_split) {
                if (index(line, "@\"c1_") == 1 || index(line, "@c1_") == 1) {
                    for (c = ustart[0]; c < uend[0]; c++) printf "%s\n", line > cf[c]
                    next
                }
                if (index(line, "@\"f1_") == 1 || index(line, "@f1_") == 1) {
                    for (c = ustart[1]; c < uend[1]; c++) printf "%s\n", line > cf[c]
                    next
                }
                if (index(line, "@\"e1_") == 1 || index(line, "@e1_") == 1) {
                    for (c = ustart[2]; c < uend[2]; c++) printf "%s\n", line > cf[c]
                    next
                }
            }
            for (c = 0; c < N; c++) printf "%s\n", line > cf[c]
            next
        }
        index($0, "; @tersus-fn ") == 1 {
            in_fn = 1
            cur_fn++
            target = cf[fn_chunk[cur_fn]]
            next
        }
        $0 == "; @tersus-fn-end" { in_fn = 0; next }
        in_fn {
            line = $0
            if (index(line, "define internal ") == 1) {
                sub(/^define internal /, "define hidden ", line)
            }
            printf "%s\n", line > target
            next
        }
        END {
            for (c = 0; c < N; c++) close(cf[c])
        }
    ' "$TERSUS_SEED" "$TERSUS_SEED"

    fail=0
    active=""
    active_n=0
    for f in "$TMP/chunks"/chunk_*.ll; do
        if [ "$use_thinlto" -eq 1 ]; then
            (CDPATH= cd -- "$TMP/chunks" && "$CLANG" -O0 -Xclang -disable-O0-optnone $PROFILE_CFLAGS -flto=thin -ffreestanding -fno-builtin -Wno-override-module -c "$(basename "$f")" -o "$(basename "${f%.ll}.o")") &
        else
            "$CLANG" -O2 $PROFILE_CFLAGS -ffreestanding -fno-builtin -Wno-override-module -c "$f" -o "${f%.ll}.o" &
        fi
        active="$active $!"
        active_n=$(( active_n + 1 ))
        if [ "$active_n" -ge "$JOBS" ]; then
            for p in $active; do
                wait "$p" || fail=1
            done
            active=""
            active_n=0
        fi
    done
    for p in $active $p_rt $p_en; do
        wait "$p" || fail=1
    done
    if [ "$fail" -ne 0 ]; then
        echo "error: parallel clang compilation failed" >&2
        exit 1
    fi

    if [ "$use_thinlto" -eq 1 ]; then
        THINLTO_JOBS=$JOBS
        case "${TERSUS_THINLTO_JOBS:-}" in
            ''|*[!0-9]*) ;;
            *)
                _tj=$(printf '%s' "$TERSUS_THINLTO_JOBS" | sed 's/^0*//')
                if [ -n "$_tj" ] && [ "${#_tj}" -le 2 ] && [ "$_tj" -ge 1 ] && [ "$_tj" -le 64 ]; then
                    THINLTO_JOBS=$_tj
                fi
                ;;
        esac
        if [ -n "${TERSUS_THINLTO_CACHE_DIR:-}" ]; then
            case "$TERSUS_THINLTO_CACHE_DIR" in
                /*) THINLTO_CACHE_ABS="$TERSUS_THINLTO_CACHE_DIR" ;;
                *) THINLTO_CACHE_ABS="$PWD/$TERSUS_THINLTO_CACHE_DIR" ;;
            esac
            mkdir -p "$THINLTO_CACHE_ABS"
            (CDPATH= cd -- "$TMP" && "$CLANG" -fuse-ld=lld -flto=thin "-Wl,--thinlto-jobs=$THINLTO_JOBS" \
                -Xlinker "--thinlto-cache-dir=$THINLTO_CACHE_ABS" \
                -Xlinker "--thinlto-cache-policy=cache_size_bytes=128m:prune_interval=0s" \
                -nostdlib -static -o "$OUT_ABS.tmp.$$" chunks/chunk_*.o runtime.o entry.o)
        else
            (CDPATH= cd -- "$TMP" && "$CLANG" -fuse-ld=lld -flto=thin "-Wl,--thinlto-jobs=$THINLTO_JOBS" \
                -nostdlib -static -o "$OUT_ABS.tmp.$$" chunks/chunk_*.o runtime.o entry.o)
        fi
    else
        "$CLANG" -nostdlib -static \
            -o "$OUT.tmp.$$" "$TMP/chunks"/chunk_*.o "$TMP/runtime.o" "$TMP/entry.o"
    fi
fi

mv "$OUT.tmp.$$" "$OUT"
echo "Built freestanding native compiler: $OUT"
