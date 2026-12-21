#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
cd -- "$(dirname "$0")/.."
dir=$(mktemp -d "$PWD/.tex.XXXXXXXX")
trap 'rm -rf -- "$dir"' EXIT
export SOURCE_DATE_EPOCH=1797850800
export FORCE_SOURCE_DATE=1
cd paper
for pass in 1 2; do
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -output-directory="$dir" main.tex >"$dir/run.log" ||
    { tail -35 "$dir/run.log"; exit 1; }
done
if grep -E 'Warning|Overfull|Missing character|Undefined control|^!' "$dir/main.log"; then
  exit 1
fi
cp "$dir/main.pdf" main.pdf
tail -4 "$dir/run.log"
sha256sum main.tex main.pdf
