import sys, time, pickle, signal
from fractions import Fraction as Fr
import geo3, tree3
from geo3 import *
T1,T2=Fr(sys.argv[1]),Fr(sys.argv[2]); per=int(sys.argv[3])
cells=list(roots_cells(T1,T2)); t0=time.time(); res=[]; hard=[]
class TO(Exception): pass
def h(s,f): raise TO
signal.signal(signal.SIGALRM,h)
for idx,G in enumerate(cells):
    g0=GST['gfail']; c0=GST['cells']
    signal.alarm(per)
    try:
        r=gsolve(G); signal.alarm(0)
        res.append((idx,r))
        if GST['gfail']>g0: hard.append((idx,'gfail',GST['gfail']-g0))
    except TO:
        hard.append((idx,'timeout',GST['cells']-c0))
    if idx%200==0: print(idx,GST,tree3.DST,round(time.time()-t0),flush=True)
print('DONE',GST,tree3.DST,round(time.time()-t0))
print('hard',len(hard),hard[:40])
pickle.dump((res,hard,GFAILS[:2000]),open(f'run3_{sys.argv[1]}_{sys.argv[2]}.pkl','wb'))
