import sys, time, pickle
from fractions import Fraction as Fr
from joint3 import solve, STAT, FAILS
from geo3 import roots_cells
from tree3 import root_state
T1,T2=Fr(sys.argv[1]),Fr(sys.argv[2])
cells=list(roots_cells(T1,T2)); t0=time.time(); res=[]
for idx,G in enumerate(cells):
    res.append((G,solve(G,root_state())))
    if idx%256==0: print(idx,STAT,round(time.time()-t0),flush=True)
print('DONE cells',len(cells),STAT,round(time.time()-t0),flush=True)
for G,S in FAILS[:5]: print('FAIL',G,S)
pickle.dump(res,open(f'cert_{sys.argv[1]}_{sys.argv[2]}.pkl','wb'))
