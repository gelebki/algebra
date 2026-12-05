"""Tiered certificate search: tier menus tried in order; failure leaves of tier t re-solved at tier t+1."""
import sys, time, signal
from fractions import Fraction as Fr
import geo3, joint3
from joint3 import solve, STAT, FAILS
from tree3 import root_state, CENTRES
R2=('A111','A122','L122a','A112','L112')
ALLR=('A111','B111','A122','L122a','A112','L112','F236')
TIERS=[([(e,0) for e in range(5)],R2),
       ([(e,f) for f in (0,1) for e in range(5)],ALLR),
       (list(CENTRES),ALLR)]
def solve_tier(G,S,t):
    geo3.ALLOWED[0],geo3.ALLOWED_RULES[0]=TIERS[t]
    FAILS.clear()
    tree=solve(G,S)
    fl=list(FAILS); FAILS.clear()
    return tree,fl
def tsolve(G,S,t=0):
    tree,fl=solve_tier(G,S,t)
    if not fl: return tree,0
    if t+1>=len(TIERS): return tree,len(fl)
    # replace each fail leaf by a re-solve at the next tier
    left=[0]
    def patch(node):
        if node[0]=='fail':
            sub,nf=tsolve(node[1],node[2],t+1); left[0]+=nf
            return ('tier',t+1,sub)
        if node[0]=='d': return ('d',node[1],[patch(c) for c in node[2]])
        if node[0]=='g': return ('g',[patch(c) for c in node[1]])
        return node
    return patch(tree),left[0]
if __name__=='__main__':
    cells=list(geo3.roots_cells(Fr(sys.argv[1]),Fr(sys.argv[2])))
    class TO(Exception): pass
    def h(s,f): raise TO
    signal.signal(signal.SIGALRM,h)
    for idx in map(int,sys.argv[3].split(',')):
        n0=STAT['nodes']; t0=time.time(); signal.alarm(int(sys.argv[4]))
        try:
            tree,nf=tsolve(cells[idx],root_state()); signal.alarm(0)
            print(idx,'nodes',STAT['nodes']-n0,'final fails',nf,round(time.time()-t0,1),flush=True)
        except TO: print(idx,'TIMEOUT',STAT['nodes']-n0,flush=True)
