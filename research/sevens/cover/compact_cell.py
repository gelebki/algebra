"""Resumable: solve listed cells not yet in cert_cells/, save one pickle per cell."""
import sys, os, time, pickle, signal
from fractions import Fraction as Fr
import geo3, joint3
from joint3 import STAT
from presplit import psolve
from tree3 import root_state
sys.setrecursionlimit(100000)
geo3.ALLOWED[0]=[(e,f) for f in (0,1) for e in range(5)]
cells=list(geo3.roots_cells(Fr(935),Fr(1873,2)))
def size(t):
    k=t[0]
    if k=='d': return 1+sum(size(c) for c in t[2])
    if k=='g': return 1+sum(size(c) for c in t[1])
    return 1
class TO(Exception): pass
def h(s,f): raise TO
signal.signal(signal.SIGALRM,h)
deadline=time.time()+float(sys.argv[3])
for idx in range(int(sys.argv[1]),int(sys.argv[2])):
    fn=f'cert_cells/{idx}.pkl'
    if os.path.exists(fn): continue
    if time.time()>deadline: break
    f0=STAT['fail']; best=None
    signal.alarm(20)
    try:
        t=joint3.solve(cells[idx],root_state()); signal.alarm(0); best=(size(t),t)
    except TO: pass
    if best is None or best[0]>3000:
        for D in (2,4):
            t2=psolve(cells[idx],root_state(),D); s2=size(t2)
            if best is None or s2<best[0]: best=(s2,t2)
    pickle.dump((idx,best[1],best[0],STAT['fail']-f0),open(fn,'wb'))
