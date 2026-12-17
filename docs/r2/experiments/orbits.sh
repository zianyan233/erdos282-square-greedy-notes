#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm "$tmp/orbits"; rmdir "$tmp"' EXIT
g++ -O3 -std=c++17 -Wall -Wextra orbits.cpp -lgmpxx -lgmp -o "$tmp/orbits"
"$tmp/orbits" 40
