import sys, time, pickle, signal
from fractions import Fraction as Fr
import joint3
from joint3 import solve, STAT, FAILS
from geo3 import roots_cells
from tree3 import root_state
T1,T2=Fr(sys.argv[1]),Fr(sys.argv[2]); lo,hi,cap=int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
cells=list(roots_cells(T1,T2)); t0=time.time(); res=[]; bad=[]
class TO(Exception): pass
def h(s,f): raise TO
signal.signal(signal.SIGALRM,h)
for idx in range(lo,min(hi,len(cells))):
    f0=STAT['fail']; n0=STAT['nodes']; signal.alarm(cap)
    try:
        r=solve(cells[idx],root_state()); signal.alarm(0); res.append((idx,r))
        if STAT['fail']>f0: bad.append((idx,'fail',STAT['fail']-f0))
    except TO:
        bad.append((idx,'timeout',STAT['nodes']-n0,STAT['fail']-f0))
    if idx%64==0: print(idx,STAT,round(time.time()-t0),'bad',len(bad),flush=True)
print('DONE',STAT,round(time.time()-t0),flush=True)
print('BAD',bad)
pickle.dump((res,bad),open(f'c4_{lo}.pkl','wb'))
