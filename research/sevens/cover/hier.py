"""Hierarchical certificate: base menu first; failure boxes re-solved with the extended menu."""
import sys, time, signal
from fractions import Fraction as Fr
import geo3, joint3, joint
from joint3 import solve, STAT, FAILS
from tree3 import root_state, CENTRES
BASE=[(e,f) for f in (0,1) for e in range(5)]
EXT=list(CENTRES)
def hsolve(G,S):
    geo3.ALLOWED[0]=BASE
    FAILS.clear()
    t=solve(G,S)
    fl=list(FAILS); FAILS.clear()
    if not fl: return t,0,0
    geo3.ALLOWED[0]=EXT
    sub={}
    for (g,s) in fl:
        sub[(id(g),id(s))]=solve(g,s)
    nf=len(FAILS); geo3.ALLOWED[0]=BASE
    return ('hier',t,sub),len(fl),nf
if __name__=='__main__':
    cells=list(geo3.roots_cells(Fr(sys.argv[1]),Fr(sys.argv[2])))
    def h(s,f): print('TIMEOUT',STAT); raise SystemExit
    signal.signal(signal.SIGALRM,h); signal.alarm(int(sys.argv[4]))
    for idx in map(int,sys.argv[3].split(',')):
        b=dict(STAT); t0=time.time()
        t,nf1,nf2=hsolve(cells[idx],root_state())
        print(idx,{k:STAT[k]-b[k] for k in STAT},'base-fails',nf1,'ext-fails',nf2,round(time.time()-t0,1),flush=True)
