import sys
from export import *
def bw(q0,q1,tau):
    return tuple((rid,dd,j) for dd in range(5) for rid in range(9) for j in range(64) if WL(q0,tau,j,dd,rid) and WU(q1-1,tau,j,dd,rid))
for w in map(int,sys.argv[1:]):
    tot=0; cache={}
    for q0 in range(0,1400,w):
        q1=min(q0+w,1400)
        for tau in range(16):
            ws=bw(q0,q1,tau)
            if ws not in cache: cache[ws]=sum(W[r]*int(covered(ws,rep[r]).sum()) for r in rows)
            tot+=cache[ws]*(q1-q0)
    print(w, tot/(1400*16*1024**2), 'cells',(1400//w)*16,'distinct sets',len(cache), flush=True)
