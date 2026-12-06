import collections, sys
from sel3 import Q, exc
D=int(sys.argv[1]); E=D//16
lo=189*D**3; hi=207*D**3-5*D
ks=list(range(0,6*D,2)); Qk={k:Q(k) for k in ks}
byD={}
for k in ks: byD.setdefault(Qk[k]%D,[]).append(k)
def ok_H(n,H):
    for k in ks:
        q=Qk[k]
        if q>n or (n-q)%H: continue
        m=(n-q)//H-H*H+1
        if 0<=m<=H*H and not exc(m): return True
    return False
surv=[]
for n in range(lo,hi+1):
    c=byD.get(n%D,[])
    if any(((n-Qk[k])//D)%3==1 for k in c if Qk[k]<=n): continue
    if n%5 not in (2,3): continue
    if ok_H(n,81*E): continue
    surv.append(n)
print(f'D={D}: survivors (blind, n=2,3 mod 5, not rescued by 81D/16): {len(surv)}; first {surv[:3]}')
import random; rng=random.Random(1); samp=rng.sample(surv,min(3000,len(surv)))
res=[]
for c in range(68,95):
    if c in (80,81): continue
    r=sum(ok_H(n,c*E) for n in samp)/len(samp)
    res.append((round(r,3),c))
res.sort(reverse=True)
print('third-scale rescue rate on survivors (c, H=cE):',[(c,r) for r,c in res[:8]])
# number of distinct B_j mod c (j<48) for a few v
def B(v,j): return (Q(2*(v+j*E))-Q(2*v))//E
for c in (81,77,75,91):
    print(c,'distinct B_j mod c over j<48 (avg over v):',sum(len(set(B(v,j)%c for j in range(48))) for v in range(E))/E)
