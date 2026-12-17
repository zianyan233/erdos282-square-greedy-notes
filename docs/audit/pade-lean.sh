#!/usr/bin/env bash
set -eo pipefail
base=$(realpath "$(dirname "$0")/..")
src="$base/proofs/PadeHeight.lean"
cd $FORMAL_CONJECTURES_DIR
flock /tmp/math-sprint-lean-build.lock lake env lean "$src" | tee "$base/audit/pade-lean.log"
