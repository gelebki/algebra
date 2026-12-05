"""Step 4. Progression n = 30185141352 (mod 33426748355 = 5*7*11*13*17*19*23*29*31): residue outside the
image of Q mod each p, so any physical scale H divisible by p is useless there.  Then exact selection
with deduplicated physical scales H = mu*2^(I+d), mu <= 32, on (a) the progression, (b) ordinary n, with
the even root position theta = t/g drawn uniformly, near 0 and near 1.  Reports misses and per-n counts
of distinct H and witnesses."""
import sys, random
from rules2 import load_raw, witnesses, Q, v2
raw=load_raw()
MOD=33426748355; RES=30185141352
for p in (5,7,11,13,17,19,23,29,31):
    img={Q(x)%p for x in range(6*p)}
    assert RES%p not in img, p
print('progression residue lies outside Q-image mod 5,7,11,13,17,19,23,29,31: verified')
def t_of(n,i):
    t=0
    for b in range(i):
        if (Q(2*t)-n)%(1<<(b+1)): t+=1<<b
    assert (Q(2*t)-n)%(1<<i)==0
    return t
def sample(kind,theta,rng,I):
    g=1<<I
    while True:
        if theta=='uniform': t=rng.randrange(g)
        elif theta=='near0': t=rng.randrange(max(1,g>>12))
        else: t=g-1-rng.randrange(max(1,g>>12))
        s0=rng.randrange((50*g**3-Q(2*t))//g+1,(400*g**3-Q(2*t))//g)
        n=Q(2*t)+g*s0
        if n%4==0: continue
        if kind=='prog':
            # adjust s0 by multiples so n = RES (mod MOD): g invertible mod MOD
            s0+=((RES-n)*pow(g,-1,MOD))%MOD; n=Q(2*t)+g*s0
            if not (50*g**3<=n<400*g**3) or n%4==0: continue
        return n
def covered(n,I,ds,MUS):
    Hs=sorted({mu*2**(I+d) for mu in MUS for d in ds})
    for H in Hs:
        w=witnesses(n,H,raw,'exact')
        if w: return H,w[0]
    return None
I=int(sys.argv[1]); N=int(sys.argv[2]); ds=[int(x) for x in sys.argv[3].split(',')]
MUS=[int(x) for x in sys.argv[4].split(',')] if len(sys.argv)>4 else list(range(1,33))
rng=random.Random(11)
for kind in ('prog','ordinary'):
    for th in ('uniform','near0','near1'):
        miss=[]; usedH=set()
        for _ in range(N):
            n=sample(kind,th,rng,I); c=covered(n,I,ds,MUS)
            if c is None: miss.append(n)
            else: usedH.add(c[0]//(1<<v2(c[0])))
        print(f'{kind:8s} theta {th:7s}: {N} samples, misses {len(miss)}; odd parts of first-hit H: {sorted(usedH)}', ('first miss '+str(miss[0])) if miss else '',flush=True)
