import random, sys
from sympy import factorint, divisors
from watson_band import icbrt, tet
def watson_ok_f(r):
    lo=icbrt(4*r)+1; hi=icbrt(8*r)
    m=r
    while m%2==0: m//=2
    for M in divisors(m):
        if lo<=M<=hi and M**3<8*r and 4*r<M**3: return M
    return None
a=int(sys.argv[1]); N=int(sys.argv[2]); rng=random.Random(5); X=8**a
tried=[]; nk=[]; fails=0; good_frac=[0,0]
for _ in range(N):
    n=rng.randrange(1873*X,8*1873*X)
    lo=n-1873*X//2; hi=n-935*X
    k=icbrt(6*lo)
    while tet(k)<lo: k+=1
    ks=[]
    while tet(k)<=hi:
        r=n-tet(k)
        if r%4==0 and 2*r<=1873*X and r>=935*X: ks.append(k)
        k+=1
    nk.append(len(ks)); t=0; found=False
    for k in ks:
        t+=1; ok=watson_ok_f(n-tet(k)); good_frac[0]+=1; good_frac[1]+=bool(ok)
        if ok: found=True; break
    tried.append(t)
    if not found: fails+=1
print(f'a={a}: admissible k per n min {min(nk)} median {sorted(nk)[len(nk)//2]}; k tried until success median {sorted(tried)[len(tried)//2]} max {max(tried)}; n with none: {fails}/{N}; per-k Watson rate {good_frac[1]/good_frac[0]:.3f}')
