import pickle, glob, sys, time, os
from fractions import Fraction as Fr
import replay
cells=replay.all_cells(Fr(935),Fr(1873,2))
done=set()
if os.path.exists('replayed2.txt'): done=set(int(x) for x in open('replayed2.txt').read().split())
t0=time.time(); n=0
for fn in sorted(glob.glob('cert_cells2/*.pkl')):
    idx,t,sz,f=pickle.load(open(fn,'rb'))
    if idx in done: continue
    if time.time()-t0>float(sys.argv[1]): break
    assert f==0
    replay.check(t,cells[idx],replay.root_state())
    open('replayed2.txt','a').write(f'{idx}\n'); n+=1
print('replayed now',n,'total replayed',len(done)+n,replay.STAT)
