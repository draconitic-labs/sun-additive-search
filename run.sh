#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mode=${1:-small}
case "$mode" in
  small|full|records) ;;
  *) echo 'Usage: bash run.sh [small|records|full]' >&2; exit 1 ;;
esac
mkdir -p work
build() {
    "${CXX:-g++}" -std=c++20 -O3 -Wall -Wextra "$1.cpp" -o "work/$2"
}
build squares/trace trace
if [ "$mode" != records ]; then
    build prime/check check
    build squares/direct direct
    build prime/sum primes
    build squares/scan squares
    work/check
    work/direct 8388621
fi
if [ "$mode" = small ]; then
    work/primes 8 100000000 >work/short
    work/squares 0 1500000000 >work/short-squares
    tail -2 work/short
    tail -2 work/short-squares
    python3 prime/direct.py work/short
    python3 squares/records.py work/short-squares work/earlier >work/short-witnesses
else
    if [ "$mode" = full ]; then
        work/primes 8 100000000000 >work/q100
        work/primes 100000000001 1000000000000 >work/q1000
        work/primes 1000000000001 2000000000000 >work/q2000
        work/squares 0 1000000000000 >work/trillion
        for log in q100 q1000 q2000 trillion; do
            sed -E 's/ (CPU|cpu) [^ ]+ / /' "work/$log" >"work/$log.clean"
            cmp "data/$log" "work/$log.clean"
        done
    fi
    python3 prime/direct.py data/q100 data/q1000 data/q2000 >work/prime-records
    python3 squares/records.py data/trillion work/earlier >work/square-records
    cmp data/prime-records work/prime-records
    cmp data/square-records work/square-records
fi
work/trace <work/earlier
echo "checks passed ($mode)"
