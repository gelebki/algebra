# Exact coverage of structured witness families on the band [7Q(H+1), 7Q(H+2)-1], centre h=H, j=0.
import math, sys
def Q(x): return (x**3-x)//6
def fam_pair_triple(H):  # (a,-a,b,-b,u,v,-u-v)
    r=math.ceil(2*math.sqrt(H)); lo=7*Q(H+1); hi=7*Q(H+2)-1; base=7*Q(H)
    sq={}  # values a^2+b^2
    for a in range(0,r+1):
        for b in range(a,r+1): sq.setdefault(a*a+b*b,True)
    sqs=sorted(sq)
    cov=set()
    for u in range(-r,r+1):
        for v in range(-r,r+1):
            w=-u-v
            if abs(w)>r: continue
            S0=u*u+u*v+v*v; T=-u*v*(u+v)//2
            for q in sqs:
                n=base+H*(q+S0)+T
                if lo<=n<=hi: cov.add(n)
    return len(cov), hi-lo+1
def fam_three_pairs(H):  # (c+d1,c-d1,c+d2,c-d2,c+d3,c-d3,-6c)
    r=math.ceil(2*math.sqrt(H)); lo=7*Q(H+1); hi=7*Q(H+2)-1; base=7*Q(H)
    cov=set()
    for c in range(-(r//6),r//6+1):
        dmax=r-abs(c)
        sums=set()
        for d1 in range(dmax+1):
            for d2 in range(d1,dmax+1):
                for d3 in range(d2,dmax+1): sums.add(d1*d1+d2*d2+d3*d3)
        for M in sums:
            n=base+(H+c)*M+21*H*c*c-35*c**3
            if lo<=n<=hi: cov.add(n)
    return len(cov), hi-lo+1
for H in (16,32,64,128,256):
    a,W=fam_pair_triple(H); b,_=fam_three_pairs(H)
    print(f'H={H}: band {W}; pair+pair+triple covers {a} ({a/W:.3f}); three pairs + (-6c) covers {b} ({b/W:.3f})')
