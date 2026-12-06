"""Rank hypothetical centre triples for the 100% interval (strips 310-311, t = 1 mod 4).
Hypothetical rule: centres c, cap = min(c)^3, class test = 'm odd or m = 2 mod 4' (the classes the current menu misses),
added to the checked menu; report the uncovered pairs left."""
import numpy as np, itertools
from export import box_witnesses, covered, WL, WU
import export
bv=np.arange(1024)
def extra(c,q,tau):
    S3=sum(x**3 for x in c); S1=sum(c); cap=min(c)**3
    out=[]
    for dd in range(5):
        for j in range(64):
            ok=(4096*S3*8**dd+4*(tau+1+16*j)**3 <= 3*4096*16*(200+q)) and (3*4096*16*(201+q)+1 <= 3*4096*cap*8**dd+4*(tau+16*j)**3+4096*S3*8**dd)
            if ok: out.append((S3,S1,dd,j))
    return out
def cov_extra(ws,a):
    cv=np.zeros(1024,bool)
    for S3,S1,dd,j in ws:
        if (S3-S1)%3: continue
        c=(bv+683*S1*2**dd+1023*683*j*(12*a*a+1023))%1024
        mu=(c>>dd)%64
        cv|=(c%2**dd==0)&((mu%4)!=0)
    return cv
base={}
for q in (310,311):
    for tau in range(16):
        ws=box_witnesses(q,tau)
        base[q,tau]={a:covered(ws,a) for a in range(1,1024,4)}
tot=sum((~v).sum() for d in base.values() for v in d.values())
print('baseline uncovered',tot)
res=[]
for c in itertools.combinations_with_replacement(range(1,9),3):
    if (sum(x**3 for x in c)-sum(c))%3: continue
    left=0
    for (q,tau),d in base.items():
        ex=extra(c,q,tau)
        for a,v in d.items():
            left+=int((~(v|cov_extra(ex,a))).sum()) if ex else int((~v).sum())
    res.append((left,c))
res.sort()
for r in res[:15]: print(r)
