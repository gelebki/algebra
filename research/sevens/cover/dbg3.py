import sys
import tree2, geo2
from geo2 import *
cells=list(roots_cells(Fr(935),Fr(937)))
G=cells[int(sys.argv[1])]
print(G)
av=avail2(G)
for c in av: print('  avail',c[0],c[1],['ev','o+','o-'][c[2]],'k',c[3],c[4][0],'I',c[5])
# unbudgeted discrete solve with larger cap
geo2.DBUDGET=200000
tree2.DFAILS.clear()
t,bad=dsolve_cached(av,G['g'],G['cs'])
print('bad',bad,'dnodes',tree2.DST)
if t is not None:
    fl=[]
    def walk(x):
        if x[0]=='fail': fl.append(x[1])
        if x[0]=='split': [walk(y) for y in x[2]]
    walk(t); print('fail leaves',len(fl)); print(fl[:3])
