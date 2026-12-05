import sys, time, pickle, signal
from fractions import Fraction as Fr
import geo3, joint3
from joint3 import STAT
from presplit import psolve
from tree3 import root_state
sys.setrecursionlimit(100000)
geo3.ALLOWED[0]=[(e,f) for f in (0,1) for e in range(5)]
cells=list(geo3.roots_cells(Fr(sys.argv[1]),Fr(sys.argv[2])))
lo,hi=int(sys.argv[3]),int(sys.argv[4])
def size(t):
    k=t[0]
    if k=='d': return 1+sum(size(c) for c in t[2])
    if k=='g': return 1+sum(size(c) for c in t[1])
    return 1
class TO(Exception): pass
def h(s,f): raise TO
signal.signal(signal.SIGALRM,h)
out=[]; tot=0; t0=time.time(); fails0=STAT['fail']
for idx in range(lo,hi):
    best=None
    signal.alarm(20)
    try:
        t=joint3.solve(cells[idx],root_state()); signal.alarm(0); best=(size(t),t)
    except TO: pass
    if best is None or best[0]>3000:
        for D in (2,4):
            t2=psolve(cells[idx],root_state(),D); s2=size(t2)
            if best is None or s2<best[0]: best=(s2,t2)
    out.append((idx,best[1])); tot+=best[0]
    if idx%128==0: print(idx,'total nodes',tot,'fails',STAT['fail']-fails0,round(time.time()-t0),flush=True)
print('DONE',lo,hi,'total nodes',tot,'fails',STAT['fail']-fails0,round(time.time()-t0),flush=True)
pickle.dump((out,[]),open(f'cmp_{lo}.pkl','wb'))
