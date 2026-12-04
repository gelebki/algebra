#!/bin/bash
# usage: measure.sh Module  (compiles Proofs/Module.lean single-threaded; reports wall time, peak RSS, olean size)
cd /home/user/algebra/lean
export PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=1
M=$1; F=Proofs/${M//.//}.lean; O=.lake/build/lib/lean/Proofs/${M//.//}
mkdir -p $(dirname $O)
start=$(date +%s.%N)
lake env lean -j1 -o $O.olean -i $O.ilean $F > /tmp/claude-0/m_$$.log 2>&1 &
pid=$!; peak=0
while kill -0 $pid 2>/dev/null; do
  r=$(ps -o rss= --ppid $pid 2>/dev/null | sort -n | tail -1); r2=$(ps -o rss= -p $pid 2>/dev/null)
  for x in $r $r2; do [ -n "$x" ] && [ "$x" -gt "$peak" ] && peak=$x; done
  timeout 0.5 tail -f /dev/null 2>/dev/null
done
wait $pid; ec=$?
end=$(date +%s.%N)
echo "module=$M exit=$ec wall=$(echo "$end - $start" | bc)s peakRSS=$((peak/1024))MB olean=$(stat -c %s $O.olean 2>/dev/null) src=$(stat -c %s $F)"
grep -v "warning\|^  \|^$\|Note\|Hint\|̵" /tmp/claude-0/m_$$.log | head -15
