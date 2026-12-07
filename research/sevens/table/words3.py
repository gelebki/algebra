"""Remaining class M == 1 mod 3 (M == 2 mod 4, H^2 < M <= 3H^2/2).  Starting from every three-square representation
v = (X,U,V) with X even and |X| > H ("bad"), search words in the reflections R_w (w in {(1,+-1,+-1)}, denominator 3),
allowing rational intermediates, for an INTEGRAL image with an even coordinate of size <= H.
Reports the minimal word length needed, over all bad representations of all M in the class, for H in a range."""
import sys, itertools
from fractions import Fraction as Fr
W=[(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]
def refl(v,w):
    d=sum(a*b for a,b in zip(v,w)); return tuple(a-Fr(2*d,3)*b for a,b in zip(v,w))
def good(v,H):
    if not all(x.denominator==1 for x in v): return False
    ev=[x for x in v if x.numerator%2==0]; od=[x for x in v if x.numerator%2!=0]
    return len(ev)==1 and len(od)==2 and abs(ev[0])<=H
def minlen(v,H,L):
    frontier={tuple(Fr(x) for x in v)}; seen=set(frontier)
    for l in range(1,L+1):
        new=set()
        for u in frontier:
            for w in W:
                r=refl(u,w)
                if r in seen: continue
                if good(r,H): return l
                seen.add(r); new.add(r)
        frontier=new
    return None
H1,H2,L=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
hist={}; worst=None
for H in range(H1,H2+1):
    for M in range(H*H+1,3*H*H//2+1):
        if M%4!=2 or M%3!=1: continue
        reps=[(X,U,V) for X in range(0,int(M**0.5)+1,2) for U in range(1,int((M-X*X)**0.5)+1,2)
              for V in [int(round((M-X*X-U*U)**0.5))] if V>=U and V%2==1 and X*X+U*U+V*V==M and X>H]
        for v in reps:
            l=minlen(v,H,L); hist[l]=hist.get(l,0)+1
            if l is None and worst is None: worst=(H,M,v)
print(f"H in [{H1},{H2}], max word length {L}: histogram of minimal lengths over bad representations: {sorted(hist.items(),key=lambda t:(t[0] is None, t[0] or 0))}")
print("first representation not repaired within the length bound:",worst)
