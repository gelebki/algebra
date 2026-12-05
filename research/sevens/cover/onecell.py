import sys, time, pickle
from fractions import Fraction as Fr
import geo3
from hier import hsolve
from joint3 import STAT
from tree3 import root_state
sys.setrecursionlimit(100000)
cells=list(geo3.roots_cells(Fr(935),Fr(1873,2)))
idx=int(sys.argv[1]); t0=time.time()
t,a,b=hsolve(cells[idx],root_state())
print('cell',idx,STAT,'fails',a,b,round(time.time()-t0),flush=True)
pickle.dump(([(idx,t)],[] if b==0 else [(idx,'fail',a,b)]),open(f'one_{idx}.pkl','wb'))
