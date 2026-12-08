#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/folded_carries"
output=$(mktemp ./_carry_kernel.XXXXXX.so)
trap 'rm -f -- "$output"' EXIT
g++ -std=c++17 -O3 -march=native -fPIC -shared -Wall -Wextra -Werror carry_kernel.cpp -o "$output"
chmod 755 "$output"
mv -f -- "$output" _carry_kernel.so
