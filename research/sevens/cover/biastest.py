import time, signal, sys
from fractions import Fraction as Fr
import joint4, geo3
from hier import hsolve
from joint3 import STAT
from tree3 import root_state
cells=list(geo3.roots_cells(Fr(935),Fr(1873,2)))
class TO(Exception): pass
def h(s,f): raise TO
signal.signal(signal.SIGALRM,h)
bias=float(sys.argv[1]); joint4.BIAS[0]=bias
for idx in map(int,sys.argv[2].split(',')):
    n0=STAT['nodes']; t0=time.time(); signal.alarm(int(sys.argv[3]))
    try:
        t,a,b=hsolve(cells[idx],root_state()); signal.alarm(0)
        print('bias',bias,idx,'nodes',STAT['nodes']-n0,round(time.time()-t0,1),'fails',a,b,flush=True)
    except TO: print('bias',bias,idx,'TIMEOUT nodes',STAT['nodes']-n0,flush=True)
