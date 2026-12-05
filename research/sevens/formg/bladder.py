"""Step 5 (pattern in b): for bmax = 2,3,...: symbolic adversary for the root of a fixed reference n at precision D,
realize it, verify the whole list fails exactly, and find the first larger b that rescues it."""
import sys, time
from fractions import Fraction as F
import symbolic as SY
from rules2 import load_raw, witnesses, Q
raw=load_raw(); I=40; g=1<<I; dlo,dhi=-2,2
nref=int(sys.argv[1]); BM=int(sys.argv[2])
def scales_for(bm):
    return [(d,b) for b in range(bm+1) for d in range(dlo-2*b,dhi-b+1) if 2**(I+d)*3**b>=2**(I+dlo) and 2**(I+d)*3**b<=2**(I+dhi)]
def even_root(n,i):
    t=0
    for bb in range(i):
        if (Q(2*t)-n)%(1<<(bb+1)): t+=1<<bb
    return t
for bmax in range(2,BM+1):
    t0=time.time(); lst=scales_for(bmax); dmin=min(d for d,b in lst); t=even_root(nref,I+dmin)
    D,Slo,Shi,tr,part=SY.build(I,t,(F(136),F(136)+F(1,64)),lst)
    res=SY.dfs_cover(tr)
    if res is None:
        print(f'bmax={bmax}: {len(lst)} scales, {len(tr)} triples: COVERED for this root (all S)',flush=True); continue
    S0,L=res; q0=Q(2*t); Smid=int((F(136)+F(1,128))*g**3-q0)//D; S=Smid-((Smid-S0)%L); n=q0+D*S
    fail=not any(witnesses(n,(1<<(I+d))*3**b,raw,'exact') for d,b in lst)
    rescue=None
    for bb in range(bmax+1,bmax+10):
        for d,b in [x for x in scales_for(bb) if x[1]==bb]:
            w=witnesses(n,(1<<(I+d))*3**b,raw,'exact')
            if w: rescue=(d,b,w[0][1]); break
        if rescue: break
    print(f'bmax={bmax}: {len(lst)} scales, {len(tr)} triples, adversary S={S0} mod {L}; realized n={n}; list fails exactly: {fail}; first rescue: {rescue}  [{time.time()-t0:.0f}s]',flush=True)
