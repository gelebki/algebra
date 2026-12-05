import sys
sys.path.insert(0,'../fixedforms')
from math import gcd
import miss_analysis as MA
from joint_frames import all_frames, forced_union
from frames import det3
from rules2 import R0, Q, icbrt, roots_mod2, v2, exc
cache={}
def joint(B,c):
    key=(B,tuple(sorted(c)))
    if key not in cache:
        res=[]
        for lam,Es in all_frames(B,c).items():
            K=8
            for d in {abs(det3(E)) for E in Es}: K=K*d//gcd(K,d)
            while K<64: K*=2
            fs,_=forced_union(B,Es,K); res.append((lam,K,fs,5*lam if B==(1,1,5) else lam))
        cache[key]=res
    return cache[key]
for n in (180775007426748561734653856542788397407,281796335106402180168438741161621357857):
    rep=[]
    for H in MA.scales(n):
        for rule in MA.raw:
            R=R0(rule['c'],H); top=n-R
            if top<0: continue
            lo=top-rule['cmin']**3*H**3; kmin=max(0,icbrt(6*max(lo,0))-2); kmax=icbrt(6*top)+2
            e=v2(H); step=1<<(e+1)
            for r0 in roots_mod2(top%(1<<e),e):
                k=r0+((kmin-r0)//step)*step
                while k<=kmax:
                    q=Q(k)
                    if k>=0 and lo<=q<=top and (top-q)%H==0:
                        m=(top-q)//H
                        if (rule['lam']*m)%rule['K'] not in rule['forced']:
                            ok=any((lam*m)%K in fs and not exc(f*m) for B in ((1,1,5),(1,1,1)) for lam,K,fs,f in joint(B,rule['c']))
                            rep.append((H,k,rule['c'],m%96,ok))
                    k+=step
    seen=set(); out=[]
    for x in rep:
        if (x[0],x[1],x[2]) not in seen: seen.add((x[0],x[1],x[2])); out.append(x)
    print('n =',n,': NOTFORCED candidates',len(out),'; jointly forced:',sum(x[4] for x in out))
    for x in out: print('   H=%d k=%d c=%s m mod 96=%d joint=%s'%x)
