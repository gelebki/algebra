import random, sys
from abctest import *
a=int(sys.argv[1]); H=2**a; random.seed(int(sys.argv[2]))
N=int(sys.argv[3])
for g in [2,3,4]:
    J=2**(g+1); res={}
    for cls in range(4):
        fa=fb=fc=0; bf=[]
        for _ in range(N):
            t=8**g*(8**random.random()); n=int(t*H**3)+random.randrange(H**2); n+=(cls-n)%4
            rows=abc(n,H,J)
            A=any(r['A'] for r in rows); B=any(r['B'] for r in rows); C=any(r['C'] for r in rows)
            fa+= not A; fb+= not B; fc+= not C
            if not B: bf.append(n)
        res[cls]=(fa,fb,fc,bf[:2])
    print(f"a={a} g={g} J={J} (N={N} per class): fails A/B/C by n mod 4:",{c:v[:3] for c,v in res.items()}, " B-fail examples:",{c:v[3] for c,v in res.items() if v[3]})
    sys.stdout.flush()
