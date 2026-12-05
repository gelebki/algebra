import pickle, sys, time
from fractions import Fraction as Fr
import replay
cells=replay.all_cells(Fr(935),Fr(1873,2))
t0=time.time(); n=0
for fn in sys.argv[1:]:
    res,bad=pickle.load(open(fn,'rb'))
    for idx,t in res:
        replay.check(t,cells[idx],replay.root_state()); n+=1
print('replayed cells',n,replay.STAT,'time',round(time.time()-t0),flush=True)
