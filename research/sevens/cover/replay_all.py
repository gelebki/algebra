import pickle, sys, time
from fractions import Fraction as Fr
import replay
T1,T2=Fr(935),Fr(1873,2)
cells=replay.all_cells(T1,T2)
trees={}
for fn in ['h_0.pkl','h_512.pkl','h_1024.pkl','h_1536.pkl','ps_1999.pkl','ps_2000.pkl','ps_2031.pkl']:
    res,bad=pickle.load(open(fn,'rb'))
    for idx,t in res: trees[idx]=t
missing=[i for i in range(len(cells)) if i not in trees]
assert not missing, missing
t0=time.time()
for idx,G in enumerate(cells): replay.check(trees[idx],G,replay.root_state())
print('FULL REPLAY OK: cells',len(cells),replay.STAT,'time',round(time.time()-t0))
pickle.dump(trees,open('cert_935_9365.pkl','wb'))
