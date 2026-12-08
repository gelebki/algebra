"""Validate the odd-lift residue formula on actual targets of the subclass:
M == 2^i mu - 3^{-1} m'(3a^2-1)/2 + 3^{-1}B (mod 2^E), with mu = R_h^(s) mod 2^E, a = r_s mod 2^(E+1), m' = m - floor(2^i tau),
and the scale consistency r_s^(g) = r_s^(h) mod g (tau_g = frac(2^i tau_h))."""
import random
from fractions import Fraction as Fr
Q=lambda x:(x**3-x)//6
def odd_root(n,g,s):
    e=g.bit_length()-1; v=0
    P=lambda v:(8*v**3+s*6*v*v+v)//3
    for b in range(e-2):
        if (P(v)-(n%g)//4)%(1<<(b+1)): v+=1<<b
    return (4*v+s)%g
E=11; MOD=2**E; inv3=pow(3,-1,MOD); bad=0; tests=0
random.seed(11)
for _ in range(60):
    k=random.choice([37,55,73,91]); h=2**k
    r0=h//64+(88-h//64)%1728+1728*random.randint(-30,30)
    R0=int(Fr(17,16)*h*h-Fr(Q(r0),h)); R0+=(150-R0)%288+288*random.randint(-1000,1000)
    n=Q(r0)+h*R0; assert n%4==0
    for s in (1,-1):
        rh=odd_root(n,h,s); assert (Q(rh)-n)%h==0 and rh%4==(s%4)
        Rh=(n-Q(rh))//h; mu=Rh%MOD; a=rh%(2**(E+1)); tau=Fr(rh,h)
        for i in range(0,5):
            g=h>>i; rg=odd_root(n,g,s)
            if rg!=rh%g: bad+=1
            q=(rh//g)
            for m in range(0,8):
                r=rg+g*m
                for (A,B) in [(3,3),(10,4),(17,5),(66,6),(129,9),(24,6),(80,8)]:
                    X=n-(g**3*A-g*B)//3-Q(r); assert X%g==0; M=X//g
                    mp=m-q; pred=(2**i*mu-inv3*mp*((3*a*a-1)//2)+inv3*B)%MOD
                    tests+=1
                    if M%MOD!=pred: bad+=1
print(f"{tests} (target, sign, scale, lift, row) checks: {bad} mismatches")
