#!/bin/bash
# full window W5 = {(H-1,0),(H,0),(H+1,0),(H,1),(H,-1)} ; also W3 = j=0 only
for H in $(seq $1 $2); do
  w5=$(./band $H $((H-1)) 0 $H 0 $((H+1)) 0 $H 1 $H -1)
  m=$(echo $w5 | cut -d' ' -f1)
  if [ "$m" != "0" ]; then echo "FAIL W5 H=$H : $w5"; fi
done
