import sys, time, signal
from fractions import Fraction as Fr
import geo3
from hier import hsolve
from joint3 import STAT
from tree3 import root_state
cells=list(geo3.roots_cells(Fr(sys.argv[1]),Fr(sys.argv[2])))
class TO(Exception): pass
def h(s,f): raise TO
signal.signal(signal.SIGALRM,h)
for idx in range(int(sys.argv[3]),int(sys.argv[4])):
    n0=STAT['nodes']; t0=time.time(); signal.alarm(int(sys.argv[5]))
    try:
        t,a,b=hsolve(cells[idx],root_state()); signal.alarm(0)
        if time.time()-t0>3: print(idx,cells[idx]['I'],cells[idx]['g'],cells[idx]['cs'],'nodes',STAT['nodes']-n0,round(time.time()-t0,1),'fails',a,b,flush=True)
    except TO: print(idx,cells[idx]['I'],'TIMEOUT',STAT['nodes']-n0,flush=True)
