import sys, time
import tree2, geo2
from geo2 import *
class Cap(Exception): pass
orig=tree2.dsolve
def capped(cs_list,S,g,depth=0):
    if tree2.DST['nodes']>CAP: raise Cap
    return orig(cs_list,S,g,depth)
tree2.dsolve=capped; geo2.dsolve=capped
CAP=10**9
cells=list(roots_cells(Fr(935),Fr(937)))
G=cells[int(sys.argv[1])]
print(G)
av=avail2(G); print('avail',len(av))
from collections import Counter
print(Counter((c[0],c[1],['ev','o+','o-'][c[2]],c[4][0]) for c in av))
CAP=tree2.DST['nodes']+int(sys.argv[2])
try:
    t=dsolve(av,dict(Z=((0,0),(0,0)),ell=(0,2),a6=None,n3=None,rho=(None,None),cs=G['cs']),G['g'])
    print('solved', dsize(t), tree2.DST)
except Cap:
    print('capped',tree2.DST)
