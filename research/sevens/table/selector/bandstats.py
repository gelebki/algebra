"""REPORT25 §4 (descriptive only): at k = 50, the first passing level and the frequency of COMPLETE misses
(no pass at any allowed (a, u)).  Deterministic seed."""
import random
from collections import Counter
from selector import *
random.seed(4); k=50; h=1<<k; C=Counter(); comp=[]; roots=Counter()
for t in range(3000):
    n=random.randrange(h**3,8*h**3)
    kk,lv,first=select(n)
    C['complete miss' if first is None else min(first[0],12)]+=1
    if first is None and len(comp)<3: comp.append(n)
    for a in lv: roots[a]+=sum(1 for x in lv[a] if x[2]!='no root in window')
nlev=max(roots)+1
print(f"k=50: levels a = 0..{nlev-1}; first passing level histogram (12 = >=12):",sorted(C.items(),key=lambda x:str(x[0])))
print("mean in-window roots per level:",[round(roots[a]/3000,3) for a in range(nlev)])
print("complete misses (first 3):",comp)
