"""Packing with integer m-intervals [lo, hi) in units of D^2 (block count >= (5/6) per unit up to O(1/D^2)).
Exact conservative ranges in D^3 units (as in the Lean range lemma): n >= h^3 + h*lo - (tiny), 3n < 4 xb^3 + 3(h^3 + h*hi).
Families on H = 16D (lifts beyond x=16 allowed: disjoint by superadditivity), H = 24D (B: x<8; C: 8<=x<16, density 1/3),
gap families on H = 12D (x < 4, injective mod 4D) and H = 14D (x < 2, injective mod 2D)."""
from fractions import Fraction as F
B_LO=F(13824); BAND=(F(3200),F(25600)); A_HI=lambda: None
def hi_ok(h,xb,hi,nmax): return F(4,3)*xb**3+h**3+h*hi < nmax
res={}
# (a) A lifts, unit x-blocks, m in [0,hi), stay below B_LO - 1
ga=F(0); blk=[]
for xa in range(16,40):
    hi=max([k for k in range(0,257) if hi_ok(16,xa+1,k,B_LO-1)],default=0)
    if hi==0: break
    ga+=F(5,6)*hi; blk.append((xa,hi))
res['(a) A lifts']=(ga,blk)
# (b) B and C x-blocks: m in [0,hi), n < 25600-1
gb=F(0); bb=[]
for xa in range(0,8):
    hi=max(k for k in range(0,577) if hi_ok(24,xa+1,k,BAND[1]-1)); gb+=F(5,6)*(hi-448); bb.append((xa,hi))
gc=F(0); cc=[]
for xa in range(8,16):
    hi=max(k for k in range(0,577) if hi_ok(24,xa+1,k,BAND[1]-1)); gc+=F(1,3)*F(5,6)*(hi-256); cc.append((xa,hi))
res['(b) B blocks']=(gb,bb); res['(b) C blocks']=(gc,cc)
# (c) gap [3200, 4096-16): H=12D, x<4 (unit blocks), m in [lo,hi) with n >= 3200, n < h14 start ; H=14D, x<2
best=None
for split in range(3300,4090,10):
    g12=F(0); g14=F(0); ok=True
    for xa in range(4):
        lo=next(k for k in range(0,145) if 12**3+12*k>=3200)
        hi=max([k for k in range(lo,145) if hi_ok(12,xa+1,k,F(split))],default=lo)
        g12+=F(5,6)*(hi-lo)
    for xa in range(2):
        lo=next((k for k in range(0,197) if 14**3+14*k>=split),None)
        if lo is None: ok=False; break
        hi=max([k for k in range(lo,197) if hi_ok(14,xa+1,k,F(4096-16))],default=lo)
        g14+=F(5,6)*(hi-lo)
    if ok and (best is None or g12+g14>best[0]): best=(g12+g14,split,g12,g14)
res['(c) gap H=12D,14D']=(best[0],best[1:])
tot=F(6400)+F(1280,3)
for k,(g,info) in res.items():
    print(f'{k}: +{float(g):.1f} D^3 = +{float(g/22400)*100:.3f}%   {info if len(str(info))<200 else str(info)[:200]}')
    tot+=g
print(f'projected total {float(tot):.1f} D^3 = {float(tot/22400)*100:.3f}%  (current Lean 30.476%)')
