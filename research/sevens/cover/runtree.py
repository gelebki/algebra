import sys, time, pickle
import tree
from tree import *
T1,T2=Fr(sys.argv[1]),Fr(sys.argv[2]); lim=int(sys.argv[3])
class Stop(Exception): pass
orig=tree.solve
def solve2(B,depth=0,maxdepth=80):
    if STATS['nodes']>lim: raise Stop
    return orig(B,depth,maxdepth)
tree.solve=solve2
t0=time.time()
try:
    res=tree.solve(root(T1,T2))
    print('DONE nodes',STATS,'time',round(time.time()-t0,1))
    pickle.dump(res,open(f'tree_{sys.argv[1]}_{sys.argv[2]}.pkl'.replace('/','_'),'wb'))
except Stop:
    print('STOPPED at limit',STATS,'time',round(time.time()-t0,1))
for B in FAILS[:5]:
    print('FAIL box T',[float(x) for x in B.T],'f0',[float(x) for x in B.f0],'fp',[float(x) for x in B.fp],'cs',B.cs,'O',B.O,'ell',B.ell,B.L,'a6',B.a6,'n3',B.n3,'rho',B.rho)
