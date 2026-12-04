#!/bin/bash
# build every module of order_full.txt in order; stop at the first failure
start=$(date +%s)
while read m; do
  ./measure.sh Cert4.$m | tee -a full_build.log | head -1
  tail -1 full_build.log | grep -q "exit=0" || { echo "FAILED at $m"; break; }
done < order_full.txt
echo "TOTAL wall $(( $(date +%s) - start ))s"
