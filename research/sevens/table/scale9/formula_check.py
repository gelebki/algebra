"""Check the closed form for the shot: scale g = 9*2^(k-4) = 9h/16, row (1,2,2), C = 2Q(g)+4Q(2g) = (17g^3-5g)/3,
r = r0 + (h/8) s  (dyadic lift at scale g forces r == r0 mod 2^(k-3)),  M = (n - C - Q(r))/g  with  n = Q(r0) + h R0:
   6912 M = 12288 R0 - 12393 h^2 + 11520 - 768 s r0^2 - 96 s^2 r0 h - 4 s^3 h^2 + 256 s   (exact identity)
and the REPORT18 subcell condition  M122 == 1 mod 3  <=>  2 R0 == r0^2 + r0 h  (mod 3)."""
import random
from fractions import Fraction as Fr
Q=lambda x:(x**3-x)//6
def lift(n,h):
    e=h.bit_length()-1; u=0
    for i in range(e):
        if (Q(2*u)-n)%(1<<(i+1)): u+=1<<i
    return 2*u
random.seed(3); bad=0; tot=0
for _ in range(400):
    k=random.randint(12,40); h=2**k; r0=h//64+64*random.randint(0,h//2**14)+2*random.randint(0,31)
    R0=int(Fr(17,16)*h*h)-random.randint(0,10**6); n=Q(r0)+h*R0
    assert lift(n,h)==r0
    g=9*h//16; C=(17*g**3-5*g)//3; assert 3*C==17*g**3-5*g
    # dyadic part of the lift at scale g: Q(r) == n - C mod 2^(k-4) forces r == r0 mod 2^(k-3) among even r
    for s in range(0,6):
        r=r0+h//8*s; X=n-C-Q(r)
        rhs=12288*R0-12393*h*h+11520-768*s*r0*r0-96*s*s*r0*h-4*s**3*h*h+256*s
        tot+=1
        if 6912*Fr(X,g)!=rhs: bad+=1
        if (X%(2**(k-4))): bad+=1         # dyadic divisibility automatic
    H=h//2; M122=(n-Q(r0+h))//H-(17*H*H-5)//3
    if (M122%3==1)!=((2*R0-r0*r0-r0*h)%3==0): bad+=1
print(f"{tot} shot evaluations + subcell tests: {bad} mismatches")
