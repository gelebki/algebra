"""Repair of the REPORT17 hole by the shot (i=1, j=1, row (1,2,2)), H = h/2, r = r0 + h.
(1) exact endpoint bounds: over the whole hole neighbourhood |nu-17/16| <= 1/409600, |t-1/128| <= 1/1440000, h >= 2^12,
    M/H^2 = 8 nu - (4/3)(2t+1)^3 - 17/3 + (2t+1+5)/(3H^2) lies strictly inside (1, 3/2);
(2) M == 2 mod 4 for every R0 == 6 mod 8 and every even r0 (residue identity, also checked exhaustively mod 64);
(3) M mod 3 as an exact function of (n mod 3, r0 mod 9, k mod 6);
(4) the regression n = 584115426624."""
from fractions import Fraction as Fr
Q=lambda x:(x**3-x)//6
nu0=Fr(17,16); t0=Fr(1,128); dn=Fr(1,409600); dt=Fr(1,1440000); Hmin=2**11
lo=8*(nu0-dn)-Fr(4,3)*(2*(t0+dt)+1)**3-Fr(17,3)            # G minimal (corrections are positive)
hi=8*(nu0+dn)-Fr(4,3)*(2*(t0-dt)+1)**3-Fr(17,3)+(2*(t0+dt)+1+5)/(3*Fr(Hmin)**2)
print(f"(1) M/H^2 in [{float(lo):.9f}, {float(hi):.9f}]  ->  1 < lo: {lo>1},  hi < 3/2: {hi<Fr(3,2)}")
# (2) residues: R = 2 R0 + 3^{-1}(0 - 1)(3 r0^2 - 1) mod 64,  M = R + 3^{-1} 5 mod 64
inv=pow(3,-1,64); bad=[(R0,a) for R0 in range(6,64,8) for a in range(0,64,2) if ((2*R0-inv*(3*a*a-1)+inv*5)%64)%4!=2]
print("(2) residue pairs (R0 == 6 mod 8, r0 even) with M not == 2 mod 4:",bad)
# (3)+(4) direct: build members of the hole family at several k and compare M mod 3 with the closed form
def member(k,w=0,z=0):
    h=2**k; r0=h//64+64*w; base=Fr(17,16)*h*h-Fr(Q(r0),h); R0=round(base); R0+=(6-R0)%64; R0+=64*z
    return h,r0,Q(r0)+h*R0
ok=0; tot=0
for k in range(13,40):
    for w in range(0,3):
        for z in range(-3,4):
            h,r0,n=member(k,w,z); H=h//2; r=r0+h
            assert (n-Q(r))%H==0 and (17*H*H-5)%3==0
            M=(n-Q(r))//H-(17*H*H-5)//3
            tot+=1
            ok+= (H*H<M<3*H*H//2+1 and 2*M<=3*H*H and M%4==2)
            # closed form for M mod 3:  H^{-1}(n - Q(r)) - (17H^2-5)/3  (mod 3);  depends on n mod 3, r mod 9, H^2 mod 9
            Hinv=pow(H%3,-1,3); cf=(Hinv*((n-Q(r))%3) - ((17*(H*H%9)-5)//3))%3
            assert cf==M%3
print(f"(3) {tot} family members: H^2 < M <= 3H^2/2 and M == 2 mod 4 for {ok}; closed form for M mod 3 verified")
n=584115426624; h=8192; H=4096; r0=128; r=r0+h
M=(n-Q(r))//H-(17*H*H-5)//3
print(f"(4) regression: r = {r}, M = {M}, M/H^2 = {float(Fr(M,H*H)):.5f}, M mod 4 = {M%4}, M mod 3 = {M%3}, 10^2+2*210^2+2*3465^2 = {10**2+2*210**2+2*3465**2}")
