import random, sys
from lemmas import *
H=2**12; random.seed(8)
# (i) n = 0 mod 4: B failure density (B = A or 6/5 lemma or L122), g=3
g=3; J=16; N=int(sys.argv[1]); fB=0; fC=0; ex=[]
for _ in range(N):
    t=8**g*(8**random.random()); n=int(t*H**3); n+=(-n)%4
    rows=abc(n,H,J)
    B=any(r['B'] or (r['F']==(1,2,2) and L122(r['m'],r['h'])) for r in rows)
    if not B: fB+=1; ex.append(n)
    if not any(r['C'] for r in rows): fC+=1
print(f"n=0 mod 4, g=3, H=2^12: {N} targets; fail B+L122: {fB}; fail C: {fC}; examples {ex[:3]}")
# (ii) n != 0 mod 4: smallest lambda that would certify each B+L122 failure via a (1,1,1) candidate with m%3!=1 (lambda* = min m/h^2)
lams=[]; none=0
for _ in range(1500):
    t=8**g*(8**random.random()); n=int(t*H**3)+random.randrange(H**2)
    if n%4==0: continue
    rows=abc(n,H,J)
    if any(r['B'] or (r['F']==(1,2,2) and L122(r['m'],r['h'])) for r in rows): continue
    c=[r['r'] for r in rows if r['F']==(1,1,1) and r['C'] and r['m']%3!=1]
    if c: lams.append(min(c))
    else: none+=1
lams.sort()
q=lambda p: lams[int(p*(len(lams)-1))] if lams else None
print(f"n!=0 mod 4: {len(lams)+none} B+L122 failures; {none} have no (1,1,1) candidate with m%3!=1; needed lambda quantiles 25/50/75/100%: {q(.25):.3f} {q(.5):.3f} {q(.75):.3f} {q(1):.3f}")
