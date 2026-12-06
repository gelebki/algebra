# Size condition for the CRT progression defeating a fixed prime pool, and image sizes of Q mod p.
import math
from sympy import nextprime
def Q(k): return (k**3-k)//6
P=[]; q=155648
while len(P)<800: q=nextprime(q); P.append(q)
assert P[0]==155653 and P[-1]==165443
lg=sum(math.log2(p) for p in P)
print(f'narrow pool: 800 primes {P[0]}..{P[-1]}, log2 prod = {lg:.1f}, log10 prod = {lg*math.log10(2):.1f}')
# band [189D^3, 207D^3-5D], length 18D^3-5D+1; meets every residue class mod prod once 18*8^i-5*2^i+1 >= prod
i=1
while 18*8**i-5*2**i+1 < math.prod(P): i+=1
print('guaranteed meeting: least i with band length >= prod =', i, '(D = 2^%d)'%i)
for p in P[:3]+[P[-1]]:
    im=len({Q(k)%p for k in range(p)})
    print(f'p={p}: |Q(Z) mod p| = {im}, missed residues {p-im} (fraction {(p-im)/p:.4f})')
dens=sum(math.log10(1-len({Q(k)%p for k in range(p)})/p) for p in P[:40])/40*800
print(f'density of n missed mod every pool prime ~ 10^{dens:.0f} (estimated from 40 primes)')
