#!/usr/bin/env bash
# 生成双语插图，然后构建站点。中文在根路径，英文在 /en/。
set -euo pipefail
cd "$(dirname "$0")/.."

TYPST="${TYPST:-typst}"
MKDOCS="${MKDOCS:-mkdocs}"

mkdir -p docs/zh/assets/figures docs/en/assets/figures

for f in figures/f*.typ; do
  name="$(basename "$f" .typ)"
  "$TYPST" compile --root . --input lang=zh "$f" "docs/zh/assets/figures/${name}.svg"
  "$TYPST" compile --root . --input lang=en "$f" "docs/en/assets/figures/${name}.svg"
done

"$MKDOCS" build --clean
