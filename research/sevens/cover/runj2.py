import sys, time, pickle
from fractions import Fraction as Fr
import joint2
from joint2 import solve, STAT, FAILS
from geo3 import roots_cells
from tree3 import root_state
T1,T2=Fr(sys.argv[1]),Fr(sys.argv[2]); lo,hi=int(sys.argv[3]),int(sys.argv[4])
cells=list(roots_cells(T1,T2)); t0=time.time(); res=[]
for idx in range(lo,min(hi,len(cells))):
    res.append((idx,solve(cells[idx],root_state())))
    if idx%25==0: print(idx,STAT,round(time.time()-t0),flush=True)
print('DONE',STAT,round(time.time()-t0),flush=True)
for G,S in FAILS[:5]: print('FAIL',G,S)
pickle.dump(res,open(f'j2_{sys.argv[1]}_{sys.argv[2]}_{lo}.pkl','wb'))
