#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
cd -- "$(dirname -- "$0")/.."
build=$(mktemp -d "$PWD/.paper.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
for pass in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$build" paper/main.tex > "$build/pass$pass" ||
      { tail -30 "$build/pass$pass"; exit 1; }
done
if grep -E 'Overfull|LaTeX Warning|Package .* Warning|undefined references' "$build/main.log"; then
    exit 1
fi
grep -A1 'Output written' "$build/main.log"
cp "$build/main.pdf" paper/main.pdf
sha256sum paper/main.tex paper/main.pdf
