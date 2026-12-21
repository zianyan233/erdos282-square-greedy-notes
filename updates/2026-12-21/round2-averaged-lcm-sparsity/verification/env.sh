#!/usr/bin/env bash
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
shared=$FORMAL_CONJECTURES_DIR
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
base=<PRIOR_WORK_ROOT>
vo=$base/wsl-codex-atg-20261221-sq-vojta-witt-bridge
inert=$base/wsl-gemini-20261221-lane5-sq-disproof-inert
core=$base/wsl-codex-core-sq-20261220
refs=(
 "$core"/proofs/{Departure,Inert}.lean
 "$vo"/ref-synthesis-sq/proofs/{TerminalLCM,SlopePacking,BlockNorm,FirstCut}.lean
 "$inert"/proofs/InertUpstream.lean
 "$vo"/proofs/{Witt,Spectral,Wronskian,Upstream,Sparse}.lean
)
build=${BUILD_DIR:-$root/.build}
export LEAN_PATH="$build"
run_lean() {
 flock /tmp/math-sprint-lean-build.lock bash -c 'cd "$1" && shift && exec lake env lean -DwarningAsError=true -s 65536 "$@"' _ "$shared" "$@"
}
compile_module() {
 local src=$1 name
 name=$(basename "$src" .lean)
 echo "Checking $name"
 run_lean --root="${src%/*}" -o "$build/$name.olean" "$src"
}
