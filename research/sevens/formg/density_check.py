"""Sampled hit rate (NOT a guarantee) for exactly the menu of density.py: H = 2^(I+d), d in [-2,2], frames with
K in {1,64}, class mode with fixed precision 64, even candidates only.  Must not fall below the computed bound."""
import random
from rules2 import load_raw, witnesses, Q
raw=[r for r in load_raw() if r['K'] in (1,64)]
I=40; g=1<<I; rng=random.Random(3); N=600; hit=0
for _ in range(N):
    n=rng.randrange(50*g**3,400*g**3)
    ok=False
    for d in range(-2,3):
        H=1<<(I+d)
        for k,name,m in witnesses(n,H,raw,'class',P=6,first=False):
            if k%2==0: ok=True; break
        if ok: break
    hit+=ok
print(f'sampled hit rate, same menu, {N} uniform n in [50,400)g^3, g=2^40: {hit/N:.4f}')
