import sys
from sel3 import Q, ok122
def run(D):
    lo=189*D**3; hi=207*D**3-5*D
    sel=[{} for _ in range(3)]
    for b in range(3):
        for t in range(D): sel[b][Q(6*t+2*b)%D]=6*t+2*b
    c0=c3=0
    for n in range(lo,hi+1):
        r=n%D; ks=[sel[b][r] for b in range(3)]
        g=[Q(k)<=n and ok122((n-Q(k))//D,D) for k in ks]
        c0+=g[0]; c3+=any(g)
    tot=hi-lo+1
    print(D,'total',tot,'old k=6t',c0,round(c0/tot,4),' three F_b',c3,round(c3/tot,4),flush=True)
for D in map(int,sys.argv[1:]): run(D)
