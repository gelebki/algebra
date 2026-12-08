#!/usr/bin/env bash
# Exact geometric union, including optional concurrent tilted coverage files.
# Output directory receives all complete progression C rows, result, complement.
set -euo pipefail
out=${1:-progression_checkpoint}
mkdir -p "$out"
shopt -s nullglob
rows=(progression_out*.log progression_stage*/accepted*.log)
if [ "${3:-}" = tilt ]; then
 rows+=(progression_tilt*converted*.log)
fi
if [ "${INCLUDE_P7:-0}" = 1 ]; then
 rows+=(progression_p7_trial/accepted*.log)
fi
awk '$1=="C" && NF==6 {
  if(!($2>=0 && $2<$3 && $3<=65536 && $4>=32768 && $4<$5 && $5<=262144 && $6==32768)) {
   print "invalid original-coordinate certificate: " FILENAME ":" FNR ": " $0 > "/dev/stderr"; exit 1
  }
  print
}' "${rows[@]}" > "$out/accepted.log"
before=(../round_next/baseline.log ../round_next/accepted_all.log publish/data/accepted_this_round.log publish_delta/data/accepted_extension.log)
python3 ../union_count.py "${before[@]}" "$out/accepted.log" > "$out/result.log"
cat "$out/result.log"
if [ "${2:-}" = complement ]; then
 python3 ../complement.py "${before[@]}" "$out/accepted.log" > "$out/remaining_rectangles.txt" 2>"$out/remaining.log"
 cat "$out/remaining.log"
fi
