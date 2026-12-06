"""Stage 1: blind family and equal-centre recovery at H = 5D and H = 81D/16."""
import sys
from sel3 import Q, ok122, exc
def run(D):
    lo=189*D**3; hi=207*D**3-5*D
    ks=list(range(0,6*D,2)); Qk=[Q(k) for k in ks]
    byD={}
    for k,q in zip(ks,Qk): byD.setdefault(q%D,[]).append((k,q))
    Hs=[5*D,81*D//16]
    tot=old=blind=rec=union=0
    for n in range(lo,hi+1):
        cands=byD.get(n%D,[])
        o=any(q<=n and ok122((n-q)//D,D) for k,q in cands)
        b=not any(((n-q)//D)%3==1 for k,q in cands if q<=n)
        new=False
        for H in Hs:
            for k,q in zip(ks,Qk):
                if q>n or (n-q)%H: continue
                m=(n-q)//H-H*H+1
                if 0<=m<=H*H and not exc(m): new=True; break
            if new: break
        tot+=1; old+=o; blind+=b; rec+=(b and new); union+=(o or new)
    return tot,old,blind,rec,union
for D in map(int,sys.argv[1:]): print(D,run(D),flush=True)
