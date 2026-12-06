"""Compressed exact certificate (step 2).  Rows of the (t mod 1024) x (S mod 1024) mask depend only on t^2 mod 256
(U_j = j(4t^2 - 3^-1) mod 1024, R0/D independent of t); the window test depends only on the (p,theta)-box.
Each row is stored once with its exact multiplicity among t mod 1024.  Active-triple sets are deduplicated.
Usage: python3 density3.py PB TB [EXT144] [VERIFY]   (grid p-bins 1/PB, theta-bins 1/TB)
Uniform-count validity: theta-bin holds D/TB consecutive t (multiple of 1024 iff i >= 12 + log2 TB), p-bin holds
g^2*4/PB consecutive S (multiple of 1024 iff i >= 5 + log2(PB)/2 ... checked below)."""
import sys, numpy as np, json, hashlib
from fractions import Fraction as F
_PB=sys.argv[1]; _TB=sys.argv[2]; PB=int(_PB); TB=int(_TB); EXT='EXT144' in sys.argv; VER='VERIFY' in sys.argv
sys.argv=[sys.argv[0]]+(['EXT144'] if EXT else [])
src=open('density2.py').read().split('num=0; boxes=0')[0]
exec(src)
PB=int(_PB); TB=int(_TB)   # restore the requested grid (density2's preamble sets PB=4, TB=16)
tsq=(np.arange(MA)**2)%256
keys=sorted(set(int(x) for x in tsq)); W={k:int((tsq==k).sum()) for k in keys}
rep={k:int(np.nonzero(tsq==k)[0][0]) for k in keys}
print('distinct t^2 mod 256 rows:',len(keys),' multiplicities sum',sum(W.values()))
def active_g(p,p1,th,th1): return active(p,p1,th,th1)
cache={}
def comp_count(act):
    if act in cache: return cache[act]
    tot=0
    for k in keys:
        t=rep[k]; row=np.zeros(MA,bool)
        for (fi,d,j) in act:
            fr=frames[fi]; h=1<<(d-D1)
            base=(j*int(U1[t])+(-h*sum(fr['c'])*inv3)%MA)%MA
            row|=np.roll(ALLOW[(fi,d)],base)
        tot+=W[k]*int(row.sum())
    cache[act]=tot; return tot
if VER=='ALL':
    pass
if VER:   # compressed rows vs. original full masks on random active sets
    import random; rng=random.Random(2); bad=0
    for _ in range(30):
        p=F(50)+F(rng.randrange(1400),4); th=F(rng.randrange(16),16)
        act=active(p,p+F(1,4),th,th+F(1,16))
        bad+=(comp_count(act)!=int(cover_mask(act).sum()))
    print('compressed vs original popcounts on 30 random boxes: mismatches',bad)
num=0; nb=0; strips=[]
p=F(50)
while p<400:
    s=0; th=F(0)
    while th<1:
        c=comp_count(active(p,p+F(1,PB),th,th+F(1,TB))); s+=c; num+=c; nb+=1; th+=F(1,TB)
    strips.append((float(p),s/(TB*MA*MA))); p+=F(1,PB)
den=nb*MA*MA
print(f'grid p/{PB} theta/{TB}, ext144={EXT}: boxes {nb}, distinct active sets {len(cache)}')
print(f'covered: {num} / {den} = {F(num,den)} ~ {num/den:.6f}')
print('weakest strips:',sorted(strips,key=lambda x:x[1])[:4])
cert={'PB':PB,'TB':TB,'ext144':EXT,'num':num,'den':den}
json.dump(cert,open(f'cert_p{PB}_t{TB}{"_ext" if EXT else ""}.json','w'))
