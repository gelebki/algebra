import random
from sixcore import *
a=10; H=2**a; h=8*H; q=h//4
# (A) h | r with centred u = 0:  Y = r/h - h^2 + 1 - 2(b^2+d^2)  ==  r/h - 3 (mod 8)
bad=0; tot=0
for m in range(935*H**3//h, 9365*H**3//(10*h)):
    r=m*h
    if r%4 or r<935*H**3 or 2*r>1873*H**3: continue
    for b,d in ((1,1),(3,5),(7,9)):
        u=centred_u(r,h,b,d); Y=Yval(r,h,b,d,u); tot+=1
        if u!=0 or (Y-(r//h-3))%8: bad+=1
    if tot>3000: break
print('h|r: centred u = 0 and Y = r/h - 3 (mod 8) in all',tot,'checks; violations',bad)
print('   squares mod 8 are {0,1,4}: centred construction impossible when r/h mod 8 not in {3,4,7}')
# (B) random band targets and adversarial families: centred vs lifts
def classify(r):
    _,c=search(r,h,lifts=(0,))
    if c: return 'centred'
    _,l=search(r,h,lifts=(-3,-2,-1,1,2,3))
    return 'lift' if l else 'none'
rng=random.Random(1)
def band_r(): 
    r=rng.randrange(935*H**3,1873*H**3//2); return r-r%4+ (4 if r-r%4<935*H**3 else 0)
from collections import Counter
fam={'random':[band_r() for _ in range(40)],
     'h|r':[ (rng.randrange(935*H**3//h+1,1873*H**3//(2*h)))*h for _ in range(20)],
     'large 2-adic (2^20|r)':[ (rng.randrange(935*H**3//2**20+1,1873*H**3//2**21))*2**20 for _ in range(20)]}
# r = 4p in band
from sympy import nextprime
p=nextprime(935*H**3//4+rng.randrange(10**6)); fam['4p']=[]
while len(fam['4p'])<20:
    fam['4p'].append(4*p); p=nextprime(p+rng.randrange(10**6))
for k,rs in fam.items():
    c=Counter(classify(r) for r in rs)
    print(f'{k:22s}',dict(c))
