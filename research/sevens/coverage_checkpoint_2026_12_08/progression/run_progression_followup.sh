#!/usr/bin/env bash
# Resume a partition: argv INPUT_STAGE OUTPUT_STAGE BINARY [SECONDS] [WORKERS] [MODE]
set -euo pipefail
input=$1; output=$2; binary=$3; seconds=${4:-300}; workers=${5:-7}; mode=${6:-default}
shopt -s nullglob
rows=("$input"/accepted*.log)
if [ "${#rows[@]}" -eq 0 ]; then exit 2; fi
for f in "${rows[@]}"; do while ! grep -q '^SUMMARY' "$f"; do sleep 2; done; done
mkdir -p "$output"
for i in $(seq 0 $((workers-1))); do : > "$output/input$i"; done
awk -v workers="$workers" -v out="$output" '$1=="P" {print $2,$3,$4,$5 >> (out "/input" (n++ % workers)) }' "${rows[@]}"
for i in $(seq 0 $((workers-1))); do
  "$binary" 3000000 "$seconds" "$output/input$i" "$mode" > "$output/accepted$i.log" 2>"$output/progress$i.log" &
done
wait
grep '^SUMMARY' "$output"/accepted*.log
