#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 || ! -x $1 || -d $1 ]]; then
    printf 'Usage: %s /path/to/trusted-tersus-seed-verify\n' "$0" >&2
    exit 2
fi
verifier=$1
if [[ $verifier != */* ]]; then verifier=./$verifier; fi
bootstrap=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../bootstrap" && pwd)

staging=$(mktemp -d "$bootstrap/.install.XXXXXXXX")
trap 'rm -rf -- "$staging"' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
for seed in runtime emitter parser frontend; do
    read -r digest _ < "$bootstrap/$seed.sha256"
    if [[ ! $digest =~ ^[0-9a-f]{64}$ ]]; then
        printf 'Invalid pin: %s.sha256\n' "$seed" >&2
        exit 1
    fi
    if "$verifier" "$digest" "$bootstrap/$seed.ll"; then
        continue
    fi
    url="https://github.com/weirdev/tersus/releases/download/bootstrap-${digest:0:12}/$seed.ll"
    curl -q --fail --silent --show-error --location --proto '=https' --proto-redir '=https' --output "$staging/$seed.ll" "$url"
    if ! "$verifier" "$digest" "$staging/$seed.ll"; then
        printf 'Downloaded %s.ll did not verify against %s.sha256\n' "$seed" "$seed" >&2
        exit 1
    fi
done
for seed in runtime emitter parser frontend; do
    if [[ -f $staging/$seed.ll ]]; then
        mv -fT -- "$staging/$seed.ll" "$bootstrap/$seed.ll"
    fi
done
