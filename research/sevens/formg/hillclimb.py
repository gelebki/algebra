"""Directed worst-case search at the original-n level.  State (t, s0): n = Q(2t) + g*s0, g = 2^I, kept on the
progression n = RES (mod MOD) and with n/g^3 near a target p.  Score = number of distinct physical scales
H in S (H = mu*2^(I+d), mu in MUS, d in DS) that certify n (exact mode).  Minimise; 0 = full-menu miss."""
import sys, random, time
from rules2 import load_raw, witnesses, Q
raw=load_raw(); MOD=33426748355; RES=30185141352
I=int(sys.argv[1]); DS=[int(x) for x in sys.argv[2].split(',')]; MUS=[int(x) for x in sys.argv[3].split(',')]
P=float(sys.argv[4]); SEED=int(sys.argv[5]); TL=float(sys.argv[6])
g=1<<I; rng=random.Random(SEED)
from rules2 import icbrt
if MUS==[0]:   # 3-smooth mode: all H = 2^a 3^b, b <= max(DS) (DS reused as BMAX), with a usable window at p
    BMAX=max(DS); hi=max(sum(x**3 for x in r['c'])/3+r['cmin']**3 for r in raw)
    n0=int(P*g**3); Hmin=icbrt(int(n0/hi)); Hmax=icbrt(n0)+1
    HS=sorted(2**a*3**b for b in range(BMAX+1) for a in range(20,200) if Hmin<=2**a*3**b<=Hmax)
else:
    HS=sorted({mu*2**(I+d) for mu in MUS for d in DS})
print('scales',len(HS),flush=True)
def make(t):
    s0=(int(P*g**3)-Q(2*t))//g
    n=Q(2*t)+g*s0; s0+=((RES-n)*pow(g,-1,MOD))%MOD; n=Q(2*t)+g*s0
    return n if n%4 else None
def score(n,stop=None):
    c=0
    for H in HS:
        if witnesses(n,H,raw,'exact'): 
            c+=1
            if stop is not None and c>stop: return c
    return c
t0=time.time(); best=None
while time.time()-t0<TL:
    t=rng.randrange(g); n=make(t)
    if n is None: continue
    sc=score(n)
    for it in range(300):
        if sc==0 or time.time()-t0>TL: break
        t2=t^(1<<rng.randrange(I)) if rng.random()<0.7 else rng.randrange(g)
        n2=make(t2)
        if n2 is None: continue
        s2=score(n2,stop=sc)
        if s2<=sc: t,n,sc=t2,n2,s2
    if best is None or sc<best[0]: best=(sc,n); print('score',sc,'n',n,'p',round(n/g**3,3),flush=True)
    if sc==0: print('FULL MISS',n,flush=True); break
