import random, sys
from collections import defaultdict
from sixfast import six_hits
LIFTS=(-3,-2,-1,0,1,2,3)
a=int(sys.argv[1]); H=2**a; h=8*H; X=H**3; rng=random.Random(7)
lo=935*X; hi=1873*X//2
# (1) h | r: hits by class of r/h mod 16
by=defaultdict(list)
for _ in range(int(sys.argv[2])):
    m=rng.randrange(lo//h+1,hi//h); r=m*h
    by[m%16].append(len(six_hits(r,h,lifts=LIFTS)))
print(f'a={a} h|r: lifted hits by (r/h mod 16): '+', '.join(f'{c}:{min(v)}/{sorted(v)[len(v)//2]}' for c,v in sorted(by.items())))
# (2) valuation sweep: r = 2^s * odd in band
for s in range(a+3,3*a+5,2):
    vals=[]
    for _ in range(6):
        o=rng.randrange(lo//2**s+1,hi//2**s)|1
        r=o*2**s
        if r<lo or r>hi: continue
        vals.append(len(six_hits(r,h,lifts=LIFTS)))
    if vals: print(f'   v2(r)={s}: lifted hits {vals}')
