import random, sys, time
from sympy import nextprime
from sixfast import six_hits
LIFTS=(-3,-2,-1,0,1,2,3)
def band(rng,X):
    r=rng.randrange(935*X,1873*X//2); r-=r%4
    return r if r>=935*X else r+4
for a in map(int,sys.argv[1].split(',')):
    H=2**a; h=8*H; X=H**3; rng=random.Random(a)
    fams={'random':[band(rng,X) for _ in range(int(sys.argv[2]))],
          'h|r':[rng.randrange(935*X//h+1,1873*X//(2*h))*h for _ in range(int(sys.argv[2]))],
          '4p':[4*nextprime(band(rng,X)//4) for _ in range(int(sys.argv[2]))]}
    t0=time.time()
    for name,rs in fams.items():
        cs=[len(six_hits(r,h)) for r in rs]; ls=[len(six_hits(r,h,lifts=LIFTS)) for r in rs]
        print(f'a={a} h={h} {name:7s} centred hits min/median {min(cs)}/{sorted(cs)[len(cs)//2]}  lifted hits min/median {min(ls)}/{sorted(ls)[len(ls)//2]}  zero-lifted {sum(1 for x in ls if x==0)}/{len(ls)}',flush=True)
    print(f'   time {time.time()-t0:.0f}s',flush=True)
