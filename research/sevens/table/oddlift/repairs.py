"""Reproduce the two odd-lift repairs of the REPORT22 witnesses exactly (quotient, residues, index bounds,
representation test), and cross-check the odd-lift rule against exhaustive residues for small g."""
import math
Q=lambda x:(x**3-x)//6
def Q3(M):
    if M<0: return False
    if M==0: return True
    while M%4==0: M//=4
    return M%8!=7
def crit344(M):
    if M<=0 or M%4 in (1,2): return False
    while M%9==0: M//=9
    return M%9!=6
# odd-lift rule, exhaustive for g = 4..2^12
def odd_roots(n,g):  # bit lifting: r == +1 and -1 mod 4
    out={}
    if n%4: return out
    for sgn in (1,-1):
        P=lambda v:(8*v**3+sgn*6*v*v+v)//3
        v=0; e=g.bit_length()-1
        for b in range(e-2):
            if (P(v)-n//4)%(1<<(b+1)): v+=1<<b
        out[sgn]=(4*v+sgn)%g
    return out
bad=0
for e in range(2,13):
    g=2**e
    for n in range(0,4*g,1 if g<=64 else 7):
        sols=[r for r in range(g) if r%2 and (Q(r)-n)%g==0]
        roots=odd_roots(n%g,g)
        if (n%4==0)!=(len(sols)>0): bad+=1
        if sols and sorted(sols)!=sorted(roots.values()): bad+=1
        if sols and sorted(r%4 for r in sols)!=[1,3]: bad+=1
print("odd-lift rule vs exhaustive residues (g = 4 .. 4096):",bad,"mismatches")
# +1 rule check
bad=0
for e in range(3,14):
    g=2**e
    for r in range(1,2000,2):
        num=3*r*r+3*r*g+g*g-1; assert num%6==0
        if (-num//6)%4!=1: bad+=1
print("+1 rule (dM = -(3r^2+3rg+g^2-1)/6 == 1 mod 4, odd r, g >= 8):",bad,"failures")
# repair 1
k=37; h=2**k; n=2758407706096627177688322269486588; r=62106878461; g=h
assert (n-Q(r))%g==0 and r%2==1
C=6*Q(g); M=(n-C-Q(r))//g
print(f"repair 1 (k=37, g=h, row (1,1,1), r={r}): M = {M}, M mod 8 = {M%8}, Q3: {Q3(M)}, 0 <= M <= g^2: {0<=M<=g*g}, r >= 0: {r>=0}, 4|n: {n%4==0}")
# repair 2
k=55; h=2**k; n=49691055669250699218925284312361879173793585798652; r=21472704932332029; g=h//4
assert (n-Q(r))%g==0 and r%2==1
C=2*Q(3*g)+4*Q(4*g); M=(n-C-Q(r))//g
print(f"repair 2 (k=55, g=h/4, row (3,4,4), r={r}): M = {M}, mod 4 = {M%4}, mod 9 = {M%9}, criterion: {crit344(M)}, 0 < M <= 27 g^2: {0<M<=27*g*g}")
