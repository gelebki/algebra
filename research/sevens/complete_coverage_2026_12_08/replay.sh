#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 progression_odds_audit_transfer.cpp -o "$tmp/audit"
g++ -O3 -std=c++17 union_seg.cpp -o "$tmp/union"
python3 verify_transfers.py
"$tmp/union" inherited_rectangles.log accepted_pass1.log accepted_pass2.log
inputs=(accepted_pass1.log accepted_pass2.log)
if [[ ${1:-} == all ]]; then inputs=(inherited_rectangles.log "${inputs[@]}"); fi
awk -v d="$tmp" '$1=="C"{print $2,$3,$4,$5 >> (d"/in" (n++%8))}' "${inputs[@]}"
pids=()
for i in {0..7}; do
  "$tmp/audit" 10000000 86400 "$tmp/in$i" seven-odd-units 4 >"$tmp/out$i" 2>"$tmp/err$i" &
  pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
LC_ALL=C sort "$tmp"/in? >"$tmp/expected"
awk '$1=="C"{print $2,$3,$4,$5}' "$tmp"/out? | LC_ALL=C sort >"$tmp/actual"
cmp "$tmp/expected" "$tmp/actual"
wc -l <"$tmp/actual"
