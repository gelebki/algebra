"""Row (3,4,4) at g = h/4, lifts r = r0 + 2g j (j = 1, 2):  M_j = 4R0 - (155g^2-11)/3 - j(3r0^2+6r0 g j+4g^2 j^2-1)/3.
(1) exact identity check;  (2) exact size bounds over the frozen REPORT17 hole (|nu-17/16|<=1/409600, |t-1/128|<=1/1440000,
h >= 2^12):  M_j/g^2 = 64 nu - (4/3)(4t+j)^3 - 155/3 + (4t+j+11)/(3g^2) must lie in (0, 27];  (3) REPORT19 regression."""
from fractions import Fraction as Fr
import random
Q=lambda x:(x**3-x)//6
def Mj(n,h,r0,j):
    g=h//4; r=r0+2*g*j; X=n-Q(r)-(2*Q(3*g)+4*Q(4*g)); assert X%g==0; return X//g
def Mj_formula(R0,r0,g,j): 
    num=3*4*R0-(155*g*g-11)-j*(3*r0*r0+6*r0*g*j+4*g*g*j*j-1); assert num%3==0; return num//3
random.seed(4); bad=0
for _ in range(300):
    k=random.randint(12,60); h=2**k; r0=2*random.randint(0,h-1); R0=random.randint(-10**30,10**40); n=Q(r0)+h*R0
    for j in (1,2):
        if Mj(n,h,r0,j)!=Mj_formula(R0,r0,h//4,j): bad+=1
print("(0) closed form for M_j: mismatches",bad)
nu0=Fr(17,16); dn=Fr(1,409600); t0=Fr(1,128); dt=Fr(1,1440000); gmin=Fr(2**12,4)
for j in (1,2):
    lo=64*(nu0-dn)-Fr(4,3)*(4*(t0+dt)+j)**3-Fr(155,3)
    hi=64*(nu0+dn)-Fr(4,3)*(4*(t0-dt)+j)**3-Fr(155,3)+(4*(t0+dt)+j+11)/(3*gmin**2)
    print(f"(1) j={j}: M_j/g^2 in [{float(lo):.6f}, {float(hi):.6f}]   0 < M_j <= 27 g^2: {lo>0 and hi<=27}")
def crit(M):
    if M<=0 or M%4 in (1,2): return False
    while M%9==0: M//=9
    return M%9!=6
n=344800963262078397209347885454784; k=36; h=2**k; r0=1073741184; R0=(n-Q(r0))//h
assert (n-Q(r0))%h==0
for j in (1,2):
    M=Mj(n,h,r0,j); g=h//4
    print(f"(2) regression k=36: M_{j} = {M}  (M/g^2 = {float(Fr(M,g*g)):.4f}, mod 4 = {M%4}, mod 9 = {M%9}); criterion passes: {crit(M)}")
