"""Piece 3 numerics (Brady, Theorem 4 for 83x^2+91y^2+99z^2) and the threshold actually needed for Q.
(a) Recompute the inequalities in Brady's proof of Theorem 4 that force rm > e^(6.6*10^6).
(b) The m-threshold that an all-n result overlapping N* = 4962545917459763548345479408217967022324565755 needs.
(c) Piece 1 at small scale: smallest log T beyond which every T-window of ratio (13/11)^(1/3) contains 2^a 3^b in an
    allowed class mod 5 (exact enumeration)."""
import math
from fractions import Fraction as Fr
# (a) constants from the paper (Lemma 8, Lemma 10 with eps = 1e-6, tau = 1/26510, Lemma 17 simplified to e^75)
tau=Fr(1,26510); eps=Fr(1,10**6)
print("Brady's exponent claim (11421/11422)(1/2+tau) < 1/2 - 1/165200 :",Fr(11421,11422)*(Fr(1,2)+tau)<Fr(1,2)-Fr(1,165200))
c_tour=math.log(5*8127360*3*9e6*math.pi/12)          # 5*8127360*(rm)^(1/2-1/165200) < t(rm)/3, t(rm) > 12 (rm)^(1/2-eps)/(9e6 pi)
gap_tour=1/165200-1e-6
print(f"tourist count (Lemma 8 vs Lemma 10): need (rm)^({gap_tour:.4e}) > e^{c_tour:.2f}  ->  log(rm) > {c_tour/gap_tour:.4e}")
gap_S=float(tau)-1/46635-2e-6; c_S=75+math.log(96*9e6*math.pi/12)
print(f"divisor sum S (Lemma 17 -> e^75 form) vs t(rm)/96: need (rm)^({gap_S:.4e}) > e^{c_S:.2f}  ->  log(rm) > {c_S/gap_S:.4e}")
L=6.6e6+math.log(83*91*99)
print(f"log(rm)^9 <= (rm)^(1/46635) at log(rm)=6.6e6+log r: 9 loglog = {9*math.log(L):.1f} vs L/46635 = {L/46635:.1f}")
dens=192/1354752
print(f"good-vertex density 192/1354752 = {dens:.3e};  1/11422 = {1/11422:.3e};  density/ln 5 = {dens/math.log(5):.3e}")
# (b) threshold needed
Nstar=4962545917459763548345479408217967022324565755+1
Tmin=(Nstar/1300000)**(1/3); mmin=46781*Tmin**2
print(f"\nN* = 4.9625e45 + 1: log N* = {math.log(Nstar):.3f};  T >= (N*/1.3e6)^(1/3): log T >= {math.log(Tmin):.3f};  m >= 46781 T^2: log m >= {math.log(mmin):.3f}")
print(f"needed: a Theorem-4-type bound valid for m, m' > e^{math.log(mmin):.2f} (about {mmin:.3e});  best justified (Brady): m, m' > e^(6.6e6)")
# (c) piece 1 density of 2^a 3^b per allowed class mod 5
Q=lambda x:(x**3-x)//6
img={Q(x)%5 for x in range(5)}
allowed={nr:sorted({Tm for Tm in range(1,5) for q in img if (pow(Tm,-1,5)*(nr-(-Tm**3-Tm)-q))%5 in (2,3)}) for nr in range(5)}
print("allowed T mod 5 for n mod 5:",allowed)
w=math.log(13/11)/3
pts={c:[] for c in range(1,5)}
for a in range(0,400):
    for b in range(0,260):
        lg=a*math.log(2)+b*math.log(3)
        if lg>200: break
        pts[pow(2,a,5)*pow(3,b,5)%5].append(lg)
for nr,cls in allowed.items():
    L=sorted(x for c in cls for x in pts[c])
    bad=[L[i] for i in range(len(L)-1) if L[i+1]-L[i]>=w and L[i]<190]
    print(f"  n == {nr} mod 5 (T classes {cls}): last log T with a window gap >= log((13/11)^(1/3)) = {w:.4f}: {max(bad) if bad else None:.3f}")
