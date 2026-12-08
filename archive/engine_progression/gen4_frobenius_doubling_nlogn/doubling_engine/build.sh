#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
build_output=$(mktemp ./_welch_doubling.XXXXXX.so)
trap 'rm -f -- "$build_output"' EXIT
"${CXX:-g++}" -std=c++17 -O3 -march=native -fPIC -shared -Wall -Wextra -Werror -pthread \
    engine.cpp -o "$build_output"
chmod 755 "$build_output"
mv -- "$build_output" _welch_doubling.so
