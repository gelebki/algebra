import sys, time
import tree2, geo2
from geo2 import *
class Cap(Exception): pass
orig=tree2.dsolve
LIM=[0]
def capped(cs_list,S,g,depth=0):
    if tree2.DST['nodes']>LIM[0]: raise Cap
    return orig(cs_list,S,g,depth)
tree2.dsolve=capped
cells=list(roots_cells(Fr(sys.argv[1]),Fr(sys.argv[2])))
print('cells',len(cells))
hard=[]; sizes=[]
for idx,G in enumerate(cells):
    av=avail2(G); base=tree2.DST['nodes']; LIM[0]=base+int(sys.argv[3])
    try:
        t=capped(av,dict(Z=((0,0),(0,0)),ell=(0,2),a6=None,n3=None,rho=(None,None),cs=G['cs']),G['g'])
        sizes.append(tree2.DST['nodes']-base)
        if hasfail(t): hard.append((idx,'fail'))
    except Cap:
        hard.append((idx,'cap'))
print('solved sizes: total',sum(sizes),'max',max(sizes),'n',len(sizes))
print('hard',len(hard),hard[:30])
