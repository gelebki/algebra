import random, pilot, sys
from pilot import dyadic_hits, BASE
i=int(sys.argv[1]); N=int(sys.argv[2]); rng=random.Random(1234)
g=2**i; lo=50*g**3; hi=400*g**3
base=new=0
for _ in range(N):
    n=rng.randrange(lo,hi)
    h,_=dyadic_hits(n,i,BASE)
    if h: base+=1
    else:
        h2,_=dyadic_hits(n,i,['O445_5','O445_9'])
        if h2: new+=1
print(f'i={i} N={N}: pointwise base (9 rules, exact windows) {base/N:.4f}; new rules add {new/N:.4f}')
