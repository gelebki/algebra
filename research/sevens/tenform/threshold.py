"""Exact union of guaranteed intervals; threshold N0(H); tail lemma via log-margin."""
from windows import *
import math, sys
L27=math.log(27)
names=list(FORMS)
def margin(names):
    # largest d such that arcs [lo+d, hi-d] (log lambda, mod log 27) still cover the circle
    def ok(d):
        arcs=[]
        for nm in names:
            g,k=asym(FORMS[nm]); lo=math.log(g+Fr(4,3))+d; hi=math.log(g+k)-d
            s=lo%L27; arcs+= [(s,s+hi-lo),(s+L27,s+hi-lo+L27)]
        arcs.sort(); pos=L27
        for x,y in arcs:
            if x>pos: return False
            pos=max(pos,y)
        return pos>=2*L27
    a,b=0.0,0.5
    for _ in range(60):
        m=(a+b)/2; (a,b)=(m,b) if ok(m) else (a,m)
    return a
MU=margin(names)
def eps_rel(F,H,r):
    # intervals contain [ (g+4/3)(1+e1) r^3, (g+k)(1-e2) r^3 ] with e = shift/(endpoint)
    g,k=asym(F); sh=max(H+1, sum(F[0])/24+sum(F[1])/3+1)
    return float(Fr(sh)/(r*r)/(g+Fr(4,3)))
def N0(Hs, bmax=None):
    """Hs: dict name->H. Returns (N0, b1): every n >= N0 is covered; proof = exact union for b<b1 plus tail for b>=b1."""
    # tail: need log(1+e) <= MU for all F at b>=b1 (e decreasing in b)
    b1=1
    while any(math.log1p(eps_rel(FORMS[nm],Hs[nm],3**b1))>MU*0.999 for nm in names): b1+=1
    # for b>=b1 shrunk arcs cover every lambda; so all n >= max_F hi_shrunk at scale b1-? : conservatively
    # every n >= 27*max_F (g+4/3)*e^{MU}*3^{3 b1} is covered by scales >= b1 (one full log-period above).
    tail_start=max(float(asym(FORMS[nm])[0]+Fr(4,3)) for nm in names)*math.exp(MU)*27*27**b1
    ivs=[]
    for b in range(0,b1+3):
        for nm in names:
            lo,hi=window(FORMS[nm],b,Hs[nm])
            if lo<=hi: ivs.append((lo,hi))
    ivs.sort(); merged=[]
    for lo,hi in ivs:
        if merged and lo<=merged[-1][1]+1: merged[-1][1]=max(merged[-1][1],hi)
        else: merged.append([lo,hi])
    T=int(tail_start)+1
    for lo,hi in merged:
        if lo<=T<=hi: return lo,b1,merged
    raise Exception("tail start not inside a merged block; increase range")
if __name__=='__main__':
    print("log-margin of the 10-form cover: MU =",MU, " (relative", math.exp(MU)-1,")")
    obs={nm:FORMS[nm][2] for nm in names}
    n0,b1,_=N0(obs); print(f"observed H: N0 = {n0} ({n0:.3e}), tail lemma from b1={b1}")
    for H in [10**e for e in range(4,19)]:
        n0,b1,_=N0({nm:max(H,obs[nm]) for nm in names}); print(f"uniform H=1e{len(str(H))-1}: N0 = {n0:.4e}  b1={b1}  <=6e26:{n0<=6*10**26}  <=1.141e27:{n0<=1141*10**24}")
