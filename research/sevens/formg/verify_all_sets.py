"""Deterministic check: for EVERY distinct active-triple set of the p/4 theta/16 grid (with or without EXT144), the
compressed 44-row count equals the popcount of the original 1024 x 1024 mask."""
import sys
EXT='EXT144' in sys.argv
sys.argv=[sys.argv[0],'4','16']+(['EXT144'] if EXT else [])
src=open('density3.py').read().split('if VER==')[0]
exec(src)
from fractions import Fraction as F
sets=set(); p=F(50)
while p<400:
    th=F(0)
    while th<1: sets.add(active(p,p+F(1,4),th,th+F(1,16))); th+=F(1,16)
    p+=F(1,4)
bad=0
for k,act in enumerate(sets):
    if comp_count(act)!=int(cover_mask(act).sum()): bad+=1
    cover_mask.cache_clear()
print(f'distinct active sets {len(sets)} (ext144={EXT}): compressed vs original mismatches {bad}')
