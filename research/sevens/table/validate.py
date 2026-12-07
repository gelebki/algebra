"""Check the closed-form residue and geometry formulas of cover.py against direct computation on random targets."""
import random
from fractions import Fraction as Fr
from rows import rows
Q=lambda x:(x**3-x)//6
def lift(n,h):   # even r in [0,2h) with Q(r) == n mod h
    e=h.bit_length()-1; u=0
    for i in range(e):
        if (Q(2*u)-n)%(1<<(i+1)): u+=1<<i
    return 2*u
N=6; MOD=2**N; inv3=pow(3,-1,MOD); bad=0; tests=0
random.seed(1)
for _ in range(3000):
    k=random.randint(10,20); h=2**k; nu=Fr(random.randint(1000,8000),1000)
    n=int(nu*h**3)+random.randint(0,h); r0=lift(n,h); R0=(n-Q(r0))//h; assert (n-Q(r0))%h==0 and 0<=r0<2*h
    t=Fr(r0,2*h); nuex=Fr(n,h**3)
    for i in range(0,4):
        hi=h>>i; q=(r0)//(2*hi); ri0=r0-2*hi*q; assert ri0==r0%(2*hi)
        for j in range(0,4):
            r=ri0+2*hi*j
            if (n-Q(r))%hi: bad+=1; continue
            R=(n-Q(r))//hi
            Rpred=(2**i*R0+inv3*(q-j)*(3*r0*r0-1))%MOD
            tests+=1
            if R%MOD!=Rpred: bad+=1
            u=Fr(r,2*hi); rho=Fr(R,hi*hi)
            exact=8**i*nuex-Fr(4,3)*u**3+u/(3*hi*hi)
            if rho!=exact: bad+=1
            for row in rows(3):
                M=R-(hi*hi*row['A']-row['B'])//3
                if (hi*hi*row['A']-row['B'])%3: bad+=1
                if (M-(R-(-inv3*row['B'])))%MOD: bad+=1
print(f"{tests} (target, scale, lift) checks; {bad} formula mismatches")
