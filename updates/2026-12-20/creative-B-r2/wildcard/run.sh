#!/bin/bash
set -euo pipefail
out=$(cd "$(dirname "$0")" && pwd)
cd $FORMAL_CONJECTURES_DIR
flock /tmp/math-sprint-lean-build.lock lake env lean "$out/${1:-HalfIntegral.lean}"
