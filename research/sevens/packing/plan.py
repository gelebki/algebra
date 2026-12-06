"""Coarse block plan for the Lean assembly (units: D, D^2, D^3).  Conservative ranges as in blk_range/blkC_range:
 n_lo = h^3 + h*lo (minus O(D) terms),  3 n_hi < 4 xb^3 + 3(h^3 + h*hi)   (blk; for blkC xb := tb + E).
Zones are separated by these bounds with margin >= 1 D^3."""
from fractions import Fraction as F
def nlo(h,lo): return F(h**3+h*lo)
def nhi(h,xb,hi): return (F(4)*xb**3+3*(h**3+h*hi))/3
plan={
 'G12':dict(h=12,xa=0,xb=4,lo=None,hi=None),
 'G14':dict(h=14,xa=0,xb=2,lo=None,hi=None),
 'A':dict(h=16,xa=0,xb=16,lo=0,hi=256),
 'L1':dict(h=16,xa=16,xb=17,lo=0,hi=None),'L2':dict(h=16,xa=17,xb=18,lo=0,hi=None),
 'B1':dict(h=24,xa=0,xb=4,lo=0,hi=None),'B2':dict(h=24,xa=4,xb=8,lo=0,hi=None),
 'C1':dict(h=24,xa=8,xb=12,lo=0,hi=None,C=True),'C2':dict(h=24,xa=12,xb=16,lo=0,hi=None,C=True)}
def maxhi(h,xb,cap,limit):
    return max(k for k in range(0,cap+1) if nhi(h,xb,k)<=limit-1)
Z3lo=nlo(24,0)-1   # B/C lower (13824 - margin)
for k in ('L1','L2'): plan[k]['hi']=maxhi(16,plan[k]['xb'],256,Z3lo)
for k in ('B1','B2','C1','C2'): plan[k]['hi']=maxhi(24,plan[k]['xb'],576,F(25600))
# gap: G14 top must be < A lower (4096 - margin); G12 top < G14 lower; G12 lower >= 3200
g14hi=maxhi(14,2,196,F(4096)-1); best=None
for g14lo in range(0,g14hi):
    l12=next(k for k in range(0,145) if nlo(12,k)>=3200)
    try: h12=maxhi(12,4,144,nlo(14,g14lo)-1)
    except ValueError: continue
    if h12<=l12: continue
    gain=F(5,6)*(4*(h12-l12)+2*(g14hi-g14lo))
    if best is None or gain>best[0]: best=(gain,l12,h12,g14lo)
_,l12,h12,g14lo=best
plan['G12'].update(lo=l12,hi=h12); plan['G14'].update(lo=g14lo,hi=g14hi)
tot=F(0)
for k,v in plan.items():
    w=v['xb']-v['xa']; dens=F(1,3) if v.get('C') else 1
    c=F(5,6)*w*(v['hi']-v['lo'])*dens; tot+=c
    xb=v['xb']+(8 if v.get('C') else 0)
    print(k,v,' count ~',float(c),' range [',float(nlo(v['h'],v['lo'])),',',float(nhi(v['h'],xb,v['hi'])),')')
print('total ~',float(tot),'D^3 =',float(tot/22400)*100,'%')
