#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/folded_carries"
out=$(mktemp ./_carry_kernel.XXXXXXXX.so)
trap 'rm -f -- "$out"' EXIT
g++ -std=c++17 -O3 -march=native -fPIC -shared -Wall -Wextra -Werror -pthread carry_kernel.cpp -o "$out"
chmod 755 "$out"
mv -f -- "$out" _carry_kernel.so
