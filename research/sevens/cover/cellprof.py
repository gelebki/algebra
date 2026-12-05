import sys, time, signal
from fractions import Fraction as Fr
import joint3
from joint3 import solve, STAT
from geo3 import roots_cells
from tree3 import root_state
cells=list(roots_cells(Fr(sys.argv[1]),Fr(sys.argv[2])))
class TO(Exception): pass
def h(s,f): raise TO
signal.signal(signal.SIGALRM,h)
lo,hi,cap=int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
for idx in range(lo,hi):
    b=STAT['nodes']; t0=time.time(); signal.alarm(cap)
    try:
        solve(cells[idx],root_state()); signal.alarm(0)
        dt=time.time()-t0
        if dt>2: print(idx,cells[idx]['I'],cells[idx]['g'],cells[idx]['cs'],'nodes',STAT['nodes']-b,round(dt,1),flush=True)
    except TO:
        print(idx,cells[idx]['I'],'TIMEOUT nodes',STAT['nodes']-b,flush=True)
print('fails',STAT['fail'])
