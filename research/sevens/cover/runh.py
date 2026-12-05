import sys, time, pickle, signal
from fractions import Fraction as Fr
import geo3
from hier import hsolve
from joint3 import STAT
from tree3 import root_state
T1,T2=Fr(sys.argv[1]),Fr(sys.argv[2]); lo,hi,cap=int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
cells=list(geo3.roots_cells(T1,T2)); t0=time.time(); res=[]; bad=[]
class TO(Exception): pass
def h(s,f): raise TO
signal.signal(signal.SIGALRM,h)
for idx in range(lo,min(hi,len(cells))):
    n0=STAT['nodes']; signal.alarm(cap)
    try:
        t,nf1,nf2=hsolve(cells[idx],root_state()); signal.alarm(0); res.append((idx,t))
        if nf2: bad.append((idx,'fail',nf1,nf2))
    except TO:
        bad.append((idx,'timeout',STAT['nodes']-n0))
    if idx%64==0: print(idx,STAT,round(time.time()-t0),'bad',len(bad),flush=True)
print('DONE',STAT,round(time.time()-t0),flush=True)
print('BAD',bad)
pickle.dump((res,bad),open(f'h_{lo}.pkl','wb'))
