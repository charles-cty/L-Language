#!/usr/bin/env bash
# Run from the root of the L checkout on Linux. Record GNU time peak RSS in KiB.
set -eu
review=$(cd "$(dirname "$0")" && pwd)
if [[ -z "${LC_EXE:-}" ]]; then
    dune build bin/main.exe
    LC_EXE=_build/default/bin/main.exe
fi
lc=$LC_EXE
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
opts=(--elements 1100000 --steps 5000000)
git rev-parse HEAD
uname -m
"${CC:-cc}" --version | head -1
"${CC:-cc}" -std=c11 -Iruntime "$review/measure.c" -o "$work/measure"
"$work/measure"
printf 'case\tresult\trss1_KiB\trss2_KiB\trss3_KiB\t64MiB_exit\trequests\tpeak_records_B\tpeak_storage_B\tmemmove_B\n'
for name in local outer body condition reserved growth update nested view; do
    src="$review/$name.l"
    "$lc" build "$src" "${opts[@]}" -o "$work/program"
    ref=$("$lc" run "$src" "${opts[@]}")
    printf '%s\t%s' "$name" "$ref"
    for i in 1 2 3; do
        /usr/bin/time -o "$work/rss" -f %M "$work/program" > "$work/out"
        test "$(cat "$work/out")" = "$ref"
        printf '\t%s' "$(cat "$work/rss")"
    done
    status=0
    prlimit --as=67108864:67108864 -- "$work/program" > "$work/out" 2> "$work/err" || status=$?
    if [[ "$status" -ne 0 ]]; then
        cat "$work/err" >&2
        exit "$status"
    fi
    test "$(cat "$work/out")" = "$ref"
    METER_CC="${CC:-cc}" CC="$review/meter-cc.sh" \
        "$lc" build "$src" "${opts[@]}" -o "$work/metered"
    "$work/metered" > "$work/out" 2> "$work/metrics"
    test "$(cat "$work/out")" = "$ref"
    printf '\t%s\t%s\n' "$status" "$(cat "$work/metrics")"
    # The two update loops must allocate and copy only during setup.
    if [[ "$name" == update || "$name" == nested ]]; then
        sed 's/while i<100 do/while i<0 do/' "$src" > "$work/setup.l"
        cmp -s "$src" "$work/setup.l" && exit 1
        METER_CC="${CC:-cc}" CC="$review/meter-cc.sh" \
            "$lc" build "$work/setup.l" "${opts[@]}" -o "$work/setup"
        "$work/setup" > "$work/out" 2> "$work/setup-metrics"
        test "$(cat "$work/out")" = "$("$lc" run "$work/setup.l" "${opts[@]}")"
        diff -u "$work/setup-metrics" "$work/metrics"
    fi
done
