"""Packing calculator (step 3).  Units: D = g/4, counts in D^3, band = [3200, 25600) D^3 (22400 D^3).
Family = (H/D = h, x-block [xa, xb) in units of D, m < L = lam*D^2 with lam in {4^a, 7*4^a} (exact exceptional count:
good = (5L+4)/6 or (5L+10)/6 >= 5L/6), extra x-density factor (1/3 for the mod-3 family C)).
Conservative output range (as proved in Lean): n >= h^3 - small, 3n < 4*(2*xb)^3/8 ... we use
   n_lo = h^3 D^3 - hD + (tet(2*xa) >= 0),   n_hi < (4/3) xb^3 + h^3 + h*lam  (D^3 units, the -hD terms ignored with margin).
Reports gain (5/6)*xwidth*lam*density for candidate extensions and checks they stay inside their assigned n-interval."""
from fractions import Fraction as F
def tet2(x): return F(4,3)*x**3            # tet(2xD) ~ (4/3) x^3 D^3 (upper bound for 3*tet < 4*(xD)^3)
def lams(maxlam):
    out=[]
    a=0
    while 4**a<=maxlam:
        out.append(4**a)
        if 7*4**a<=maxlam: out.append(7*4**a)
        a+=1
    return sorted(out)
def best_lam(h,xb,nmax,lo_lam=0):
    """largest admissible lam with (4/3)xb^3 + h^3 + h*lam < nmax and lam <= h^2."""
    cands=[l for l in lams(h*h) if tet2(xb)+h**3+h*l < nmax]
    return max(cands) if cands else 0
base=F(6400)+F(1280,3)
print('current Lean (band_density4): >=',float(base),'D^3 =',float(base/22400))
# (a) A-lifts: h=16, x in [16, 16+w) blocks of width 1 (unit D), n < 13824 - margin
gainA=F(0); blocks=[]
for xa in range(16,40):
    lam=best_lam(16,xa+1,F(13824)-1)
    if lam==0: break
    gainA+=F(5,6)*1*lam; blocks.append((xa,lam))
print('(a) A lifts h=16, unit x-blocks:',blocks,' gain',float(gainA),'D^3 =',float(gainA/22400))
# (b) B x-blocks: h=24, x in [0,8): current lam=448 (n<25600); C: x in [8,16) density 1/3, current lam=256
gainB=F(0); bb=[]
for xa in range(0,8):
    lam=best_lam(24,xa+1,F(25600)-1); gainB+=F(5,6)*(lam-448 if lam>448 else 0); bb.append((xa,lam))
gainC=F(0); cc=[]
for xa in range(8,16):
    lam=best_lam(24,xa+1,F(25600)-1); gainC+=F(1,3)*F(5,6)*(lam-256 if lam>256 else 0); cc.append((xa,lam))
print('(b) B blocks:',bb,' gain',float(gainB/22400),'; C blocks:',cc,' gain',float(gainC/22400))
# (c) gap [3200, 4096-16): I-rule families h=12 (E=4: x<4), h=14 (E=2: x<2) with m-intervals [m0, m0+L)
print('(c) gap [50,64)g^3 = [3200,4096) D^3 needs m-intervals not starting at 0; count lemma only for [0,L) ranges:'
      ' needs a shifted-range exceptional count (not yet proved)')
print('total with (a)+(b):',float((base+gainA+gainB+gainC)/22400))
