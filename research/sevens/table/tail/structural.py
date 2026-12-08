"""REPORT24 §4: the structural obstruction for scales divisible by a prime p >= 5.
If p | g then every pair centre a*g is divisible by p, so C = sum 2Q(a g) == 0 (mod p) (2Q(x) = x(x^2-1)/3, p != 3),
and the integrality Q(r) == n - C (mod g) forces Q(r) == n (mod p).  If n mod p is not in Im_p = Q(F_p), NO template
(any rows, any box, any singleton) at any scale divisible by p is integral.  Q is never onto F_p (Q(0)=Q(1)=Q(-1)=0).
This script: |Im_p|, the structural escape (p - |Im_p|)/p, the exact e_p of eprime.py, and their split."""
from fractions import Fraction as Fr
import re
Q=lambda x:(x**3-x)//6
ep={}
for f in ('eprime_a.txt','eprime_b.txt','eprime_c.txt'):
    for line in open(f):
        m=re.match(r"p=(\d+):.*escape (\d+) -> e_p = (\d+)/(\d+)",line)
        if m: ep[int(m.group(1))]=Fr(int(m.group(3)),int(m.group(4)))
print(" p  |Im_p|  structural (p-|Im|)/p   exact e_p   e_p - structural")
for p in [5,7,11,13,17,19,23,29,31,37]:
    inv6=pow(6,-1,p); Im={((x**3-x)*inv6)%p for x in range(p)}
    assert all(((x**3-x)*inv6)%p==Q(x)%p for x in range(200))
    st=Fr(p-len(Im),p)
    print(f"{p:3d} {len(Im):5d}   {str(st):>8} = {float(st):.4f}      {float(ep[p]):.4f}      {float(ep[p]-st):+.4f}")
# exact non-integrality check on random big n with n mod p outside Im: brute force all r mod p*... any template
import random
random.seed(5); bad=0
for _ in range(2000):
    p=random.choice([5,7,11,13]); inv6=pow(6,-1,p); Im={((x**3-x)*inv6)%p for x in range(p)}
    n=random.randrange(10**30); 
    if n%p in Im: continue
    g=p*random.choice([1,3,9])*2**random.randint(0,20); a=random.choice([(1,1,1),(1,2,2),(3,4,4),(2,2,8)])
    C=sum(2*Q(x*g) for x in a)
    if any((n-C-Q(r))%p==0 for r in range(p)): bad+=1
print("random check: n mod p not in Im_p  =>  Q(r) != n - C (mod p) for every r:",bad,"violations")
