"""Step 1: fixed t, vary s0.  n = Q(2t) + g*s0 in [P, P+1/64]*g^3 (exact rational interval), optionally on the
progression n = RES (mod MOD) (CRT), with s0's residues mod 2^A and mod 3^B chosen independently.
Score = number of 3-smooth scales H = 2^a 3^b (b <= BMAX, a >= 20, usable window near P) that certify n (exact mode).
Hill-climb over (s0 mod 2^A, s0 mod 3^B, free remainder)."""
import sys, random, time
from fractions import Fraction as F
from rules2 import load_raw, witnesses, Q, icbrt
raw=load_raw(); MOD=33426748355; RES=30185141352
I=40; g=1<<I
n_seed=int(sys.argv[1]); PROG=sys.argv[2]=='prog'; A=int(sys.argv[3]); B=int(sys.argv[4]); BMAX=int(sys.argv[5])
SEED=int(sys.argv[6]); TL=float(sys.argv[7]); P=F(136); W=F(1,64)
def even_root(n,i):
    t=0
    for b in range(i):
        if (Q(2*t)-n)%(1<<(b+1)): t+=1<<b
    return t
t=even_root(n_seed,I); q0=Q(2*t)
lo=-(-(P*g**3-q0)//g); hi=((P+W)*g**3-q0)//g          # s0 range (exact)
lo=int(lo); hi=int(hi)
hiP=max(sum(x**3 for x in r['c'])/3+r['cmin']**3 for r in raw)
n0=int(P*g**3); Hmin=icbrt(int(n0/hiP)); Hmax=icbrt(n0)+1
HS=sorted(2**a*3**b for b in range(BMAX+1) for a in range(20,200) if Hmin<=2**a*3**b<=Hmax)
M2=1<<A; M3=3**B; modP=MOD if PROG else 1
sP=((RES-q0)*pow(g,-1,MOD))%MOD if PROG else 0
from math import lcm
Lall=lcm(M2,M3,modP)
def realize(c2,c3,rnd):
    # s0 = c2 (mod 2^A), c3 (mod 3^B), sP (mod MOD); then place inside [lo,hi] using rnd
    x=c2; m=M2
    for (c,mm) in ((c3,M3),(sP,modP)):
        if mm==1: continue
        x=x+m*(((c-x)*pow(m,-1,mm))%mm); m=m*mm
    base=lo+((x-lo)%Lall); cnt=(hi-base)//Lall
    return base+Lall*(rnd%(cnt+1))
def score(n,stop=None):
    c=0; who=[]
    for H in HS:
        w=witnesses(n,H,raw,'exact')
        if w:
            c+=1; who.append((H,w[0][1]))
            if stop is not None and c>stop: return c,who
    return c,who
rng=random.Random(SEED); t0=time.time()
state=(rng.randrange(M2),rng.randrange(M3),rng.randrange(1<<60))
n=q0+g*realize(*state); assert (n-q0)%g==0 and P*g**3<=n<=(P+W)*g**3 and n%4==n_seed%4
if PROG: assert n%MOD==RES
sc,who=score(n); best=(sc,n,who); evals=1
while time.time()-t0<TL and sc>0:
    c2,c3,r=state
    mv=rng.random()
    if mv<0.4: c2^=1<<rng.randrange(A)
    elif mv<0.8: c3=(c3+rng.choice((1,-1))*3**rng.randrange(B))%M3
    else: r=rng.randrange(1<<60)
    n2=q0+g*realize(c2,c3,r); s2,w2=score(n2,stop=sc); evals+=1
    if s2<=sc:
        state,sc,n,who=(c2,c3,r),s2,n2,w2
        if sc<best[0]: best=(sc,n,who); print(f'  score {sc} n {n}',flush=True)
print(f't fixed (t={t}), prog={PROG}, A={A}, B={B}, scales {len(HS)}, evals {evals}: best score {best[0]}; n {best[1]}; surviving {best[2][:6]}')
