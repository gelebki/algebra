#!/bin/bash
# Usage: scanq.sh Hlo Hhi QLIST [QLIST ...]  -> per H, misses of the five-window family restricted to quartet sums in each QLIST
lo=$1; hi=$2; shift 2
for H in $(seq $lo $hi); do
  W="$((H-1)) 0 $H 0 $((H+1)) 0 $H 1 $H -1"; line="$H"
  for L in "$@"; do line="$line | q in {$L}: $(Q4=$L ./bandq $H $W)"; done
  echo "$line"
done
