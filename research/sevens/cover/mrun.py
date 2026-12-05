import sys, time, signal, pickle
from fractions import Fraction as Fr
from collections import Counter
import mjoint2
from mjoint2 import solve, STAT, size
from geo3 import roots_cells
from tree3 import root_state
cells=list(roots_cells(Fr(935),Fr(1873,2)))
idx=int(sys.argv[1])
def h(s,f): raise KeyboardInterrupt
signal.signal(signal.SIGALRM,h); signal.alarm(int(sys.argv[2]))
t0=time.process_time()
try:
    t=solve(cells[idx],root_state()); signal.alarm(0); res='done'
    C=Counter()
    def walk(x):
        C[x[0]]+=1
        if x[0]=='d': [walk(c) for c in x[2]]
        elif x[0]=='g': [walk(c) for c in x[1]]
        elif x[0]=='tier': walk(x[2])
    walk(t); pickle.dump(t,open(f'mtree_{idx}.pkl','wb'))
except KeyboardInterrupt: res='TIMEOUT'; C={}
print(idx,res,dict(STAT),'cpu',round(time.process_time()-t0,1),'composition',dict(C),flush=True)
