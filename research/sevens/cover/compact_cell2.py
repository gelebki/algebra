"""Resumable two-tier certificate: base menu (coarse geometry limit) then extended menu on failure leaves."""
import sys, os, time, pickle, signal
from fractions import Fraction as Fr
import geo3, joint3, joint
from joint3 import STAT, FAILS
from presplit import psolve
from tree3 import root_state, CENTRES
sys.setrecursionlimit(100000)
BASE=[(e,f) for f in (0,1) for e in range(5)]
cells=list(geo3.roots_cells(Fr(935),Fr(1873,2)))
def size(t):
    k=t[0]
    if k=='d': return 1+sum(size(c) for c in t[2])
    if k=='g': return 1+sum(size(c) for c in t[1])
    if k=='tier': return 1+size(t[2])
    return 1
def patch(t):
    k=t[0]
    if k=='fail':
        geo3.ALLOWED[0]=list(CENTRES); joint.MIN=Fr(1,2**12)
        sub=joint3.solve(t[1],t[2])
        geo3.ALLOWED[0]=BASE; joint.MIN=Fr(1,2**7)
        return ('tier',1,sub)
    if k=='d': return ('d',t[1],[patch(c) for c in t[2]])
    if k=='g': return ('g',[patch(c) for c in t[1]])
    return t
class TO(Exception): pass
def h(s,f): raise TO
signal.signal(signal.SIGALRM,h)
deadline=time.time()+float(sys.argv[3])
for idx in range(int(sys.argv[1]),int(sys.argv[2])):
    fn=f'cert_cells2/{idx}.pkl'
    if os.path.exists(fn): continue
    if time.time()>deadline: break
    geo3.ALLOWED[0]=BASE; joint.MIN=Fr(1,2**7)
    best=None
    for D in (0,2,4):
        signal.alarm(30)
        try:
            t=psolve(cells[idx],root_state(),D) if D else joint3.solve(cells[idx],root_state())
            signal.alarm(0)
            s=size(t)
            if best is None or s<best[0]: best=(s,t)
            if s<=3000: break
        except TO: pass
    if best is None: continue      # leave for a later pass
    f0=len(FAILS); FAILS.clear()
    t=patch(best[1])
    left=len(FAILS); FAILS.clear()
    pickle.dump((idx,t,size(t),left),open(fn,'wb'))
