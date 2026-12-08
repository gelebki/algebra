"""Exact reproduction of the interior miss (h = 2^60) for the frozen dyadic menu."""
import sys
from fractions import Fraction as Fr
from rows import rows, Q3
Q=lambda x:(x**3-x)//6
def crit344(M):
    if M<=0 or M%4 in (1,2): return False
    while M%9==0: M//=9
    return M%9!=6
k=60; h=1<<k
n=2069062014389201055262519777682414630002857223679751566
r0=1488277600439486316; R0=1318083594854942206765778343768321936
assert n==Q(r0)+h*R0 and r0%2==0 and 0<=r0<2*h
print("nu =",float(Fr(n,h**3)),"t =",float(Fr(r0,2*h)),"n mod 4 =",n%4)
MENU=[(r['t'],r['P'],r['m']) for r in rows(3)]+[((3,4,4),crit344,3)]
counts=[]; allshots=[]
for i in range(9):
    g=h>>i; base=r0%(2*g); c=0
    for (t,P,m) in MENU:
        C=sum(2*Q(a*g) for a in t); j=0
        while True:
            r=base+2*g*j
            if Q(r)>n: break
            X=n-C-Q(r); assert X%g==0; M=X//g
            if 0<=M<=m**3*g*g:
                c+=1; allshots.append((i,t,j,r,M,P(M)))
            j+=1
    counts.append(c)
print("standard-box shots by scale i=0..8:",counts,"total",sum(counts))
print("working:",[s for s in allshots if s[5]])
for (i,t,j,r,M,ok) in allshots:
    print(f"  i={i} row={t} j={j} M/g^2={float(Fr(M,(h>>i)**2)):.5f} M mod 64={M%64} v2={ (M&-M).bit_length()-1 } ok={ok}")
