import sys, random, statistics
from fractions import Fraction as Fr
from collections import Counter
from joint import probe, choose, dsplit, gsplit
from geo3 import roots_cells
from tree3 import root_state
cells=list(roots_cells(Fr(935),Fr(937)))
for idx in map(int,sys.argv[2].split(',')):
    rng=random.Random(2); per=[]; kinds=Counter()
    for _ in range(int(sys.argv[1])):
        s,k=probe(cells[idx],root_state(),rng); per.append(s); kinds[k]+=1
    print(idx,cells[idx]['I'],'est size',f'{statistics.mean(per):.3g}','median',statistics.median(per),'max',f'{max(per):.3g}',dict(kinds),flush=True)
