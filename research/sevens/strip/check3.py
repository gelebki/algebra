from check2 import Q, RULES, try_rule
import random, math
def selF(n,Dp,b):
    # all t< Dp with Q(6t+2b) = n mod Dp ; brute via lifting is hard for 3-part; use CRT lifting over 2 and 3 parts
    # simple: iterate t over residues solving progressively (Dp = 2^a 3^c)
    sols=[0]; mod=1
    a=0;c=0;x=Dp
    while x%2==0: x//=2;a+=1
    while x%3==0: x//=3;c+=1
    primes=[2]*a+[3]*c
    for p in primes:
        new=[]
        for t0 in sols:
            for d in range(p):
                t=t0+d*mod
                if (Q(6*t+2*b)-n)%(mod*p)==0: new.append(t)
        sols=new; mod*=p
    return sols
def cands(n, i, extra3=(0,1,2)):
    ks=set()
    for c in extra3:
        for a in range(i-4,i+2):
            Dp=2**a*3**c
            for b in range(3):
                for t in selF(n,Dp,b):
                    for l in range(0,12):
                        k=6*(t+l*Dp)+2*b
                        if Q(k)<=n: ks.add(k)
    return ks
def scales(r):
    out=[]
    for a in range(0,80):
        for c in range(0,4):
            H=2**a*3**c
            if r%H==0:
                rho=r/H**3
                if 0.9<=rho<=500: out.append(H)
    return out
def check(n,i):
    for k in sorted(cands(n,i),reverse=True):
        r=n-Q(k)
        for H in scales(r):
            for name in RULES:
                if try_rule(r,H,name)=='ok': return (k,H,name)
    return None
if __name__=='__main__':
    import sys
    i=int(sys.argv[1]); N=int(sys.argv[2]); lo,hi=float(sys.argv[3]),float(sys.argv[4]); D=2**i
    rng=random.Random(3); f=0
    for _ in range(N):
        n=rng.randrange(int(lo*D**3),int(hi*D**3))
        if check(n,i) is None: f+=1
    print('fails',f,'of',N)
