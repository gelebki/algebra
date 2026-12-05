import random
from rules2 import load_raw, witnesses, Q
raw=load_raw(); I=40; g=1<<I; MOD=33426748355; RES=30185141352
rng=random.Random(5)
def cnt(n,d,MUS):
    return sum(1 for H in sorted({mu*2**(I+d) for mu in MUS}) if witnesses(n,H,raw,'exact'))
for kind in ('ordinary','prog'):
    for _ in range(2):
        n=rng.randrange(100*g**3,200*g**3)
        if kind=='prog': n+= (RES-n)%MOD
        print(kind,n%4,[cnt(n,d,range(1,33)) for d in (-12,-8,-5,-2,0,2,5)],flush=True)
