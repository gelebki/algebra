import sys, random
from fractions import Fraction as Fr
from collections import Counter
from joint import choose, dsplit, gsplit, av
from geo3 import roots_cells
from tree3 import root_state, status
cells=list(roots_cells(Fr(935),Fr(937)))
G=cells[int(sys.argv[1])]; rng=random.Random(int(sys.argv[2]))
best=None
for trial in range(300):
    g,S=G,root_state(); path=[]
    while True:
        kind,x=choose(g,S)
        if kind in ('ok','empty'): break
        if kind=='d': kids=[(g,K) for K in dsplit(S,x)]; path.append(str(x))
        else: kids=[(K,S) for K in gsplit(g)]; path.append('G')
        g,S=rng.choice(kids)
    if best is None or len(path)>len(best[0]): best=(path,g,S,x)
path,g,S,x=best
print('longest path len',len(path)); print(' '.join(path))
print('final G',g); print('final S',S); print('leaf',x[:5],x[5][0])
A=av(g); print('n avail',len(A))
print(Counter((c[0],c[1],c[2],['ev','o+','o-'][c[3]],c[4]) for c in A))
