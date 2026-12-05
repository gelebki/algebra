"""Watson's six-term lemma on the band: odd M | r with M^3 < 8r and 4r < M^3."""
import random, sys
from math import isqrt
def icbrt(x):
    r=int(round(x**(1/3)))
    while r**3>x: r-=1
    while (r+1)**3<=x: r+=1
    return r
def tet(k): return (k**3-k)//6
def watson_ok(r):
    lo=icbrt(4*r)+1; hi=icbrt(8*r)
    if hi**3==8*r: hi-=1
    # odd divisor M in [lo,hi]: enumerate divisors via small cofactor d = r/M in [r/hi, r/lo]
    dlo=r//hi; dhi=r//lo+1
    for d in range(max(1,dlo),dhi+1):
        if r%d==0:
            M=r//d
            if M%2==1 and lo<=M<=hi and M**3<8*r and 4*r<M**3: return M
    return None
def main(a,N,seed):
    rng=random.Random(seed); X=8**a
    # (1) random band residuals
    bad=0
    for _ in range(N):
        r=rng.randrange(935*X,1873*X//2+1); r-=r%4
        if r<935*X: r+=4
        if not watson_ok(r): bad+=1
    print(f'a={a}: band r (4|r) without a Watson divisor: {bad}/{N} = {bad/N:.3f}')
    # (2) selection: for random n in [1873X, 8*1873X), all k with r=n-tet(k) in band and 4|r
    worst=None; nk=[]; fails=0
    for _ in range(N//10):
        n=rng.randrange(1873*X,8*1873*X)
        ks=[]; good=0
        k=2
        # k range: tet(k) in [n-936.5X, n-935X]
        lo=n-1873*X//2; hi=n-935*X
        k=icbrt(6*max(lo,0)); 
        while tet(k)<lo: k+=1
        while tet(k)<=hi:
            r=n-tet(k)
            if r%4==0 and 2*r<=1873*X and r>=935*X:
                ks.append(k)
                if watson_ok(r): good+=1
            k+=1
        nk.append(len(ks))
        if good==0: fails+=1
    print(f'   selection: admissible k per n min {min(nk)} median {sorted(nk)[len(nk)//2]}; n with NO Watson-good k: {fails}/{len(nk)}')
if __name__=='__main__':
    for a in map(int,sys.argv[1].split(',')): main(a,int(sys.argv[2]),1)
    print('4p examples:',[ (p, watson_ok(4*p)) for p in (1000003,)])
