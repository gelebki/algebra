#!/usr/bin/env bash
set -euo pipefail
binary=$1
seconds=${2:-360}
workers=${3:-6}
mode=${4:-default}
for i in 0 1 2 3; do
  while ! grep -q '^SUMMARY' progression_out$i.log; do sleep 2; done
done
mkdir -p progression_stage2
for i in $(seq 0 $((workers-1))); do : > progression_stage2/input$i; done
awk -v workers="$workers" '$1=="P" {print $2,$3,$4,$5 >> ("progression_stage2/input" (n++ % workers)) }' progression_out*.log
for i in $(seq 0 $((workers-1))); do
  "$binary" 3000000 "$seconds" progression_stage2/input$i "$mode" > progression_stage2/accepted$i.log 2>progression_stage2/progress$i.log &
done
wait
grep '^SUMMARY' progression_stage2/accepted*.log
