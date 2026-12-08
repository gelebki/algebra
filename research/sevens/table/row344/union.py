"""Union certificate for the subcell (R0 == 6 mod 8, 2R0 == r0^2 + r0 h mod 3), k == 1 mod 3 phases (and all phases).
Shots:  (3,4,4) at g = h/4, j = 1,2 (criterion: M == 0,3 mod 4 and M != 9^s(9t+6));
        g = d*2^(k-i) shots of REPORT19 (exact sizes in ../scale9/sizes9.py, sizes_d.py):
          d=9,i=4: (1,2,2) s=0..5, (1,1,2) s=10,11, (1,1,1) s=13;   d=3,i=2: (1,1,1) s=3;   d=3,i=4: (1,1,4) s=14.
General shot:  N = L*M = 3*8^i R0 - d^3 A h^2 + d 4^i B - 3*4^i s r0^2 - 3*2^(i+1) r0 h s^2 - 4 h^2 s^3 + 4^i s,
L = 3 d 4^i;  M integral iff L | N;  M mod 64 = (N mod 64L)/L.  N mod 64L depends on (R0 mod d 2^max(6-i,0),
r0 mod 32 d, h mod 3d, and k >= k0): class space R0 mod 144, r0 mod 1728, k mod 18 (h mod 27 has period 18).
Criteria (finite sufficient classes mod 64, from ../rows.py): (1,1,1),(1,2,2): Q3(M); (1,1,2): Q3(2M); (1,1,4): Q3(M), M != 3 mod 8."""
import random
from fractions import Fraction as Fr
from collections import Counter
from rows import Q3, v2
Q=lambda x:(x**3-x)//6
SHOTS=[(9,4,17,5,s,'122') for s in range(6)]+[(9,4,10,4,10,'112'),(9,4,10,4,11,'112'),(9,4,3,3,13,'111'),
       (3,2,3,3,3,'111'),(3,4,66,6,14,'114')]
def Nval(R0,r0,h,d,i,A,B,s): return 3*8**i*R0-d**3*A*h*h+d*4**i*B-3*4**i*s*r0*r0-3*2**(i+1)*r0*h*s*s-4*h*h*s**3+4**i*s
# --- formula check against the definition ---
random.seed(9); bad=0
for _ in range(200):
    k=random.randint(14,50); h=2**k; r0=2*random.randint(0,h-1); R0=random.randint(0,10**35); n=Q(r0)+h*R0
    for (d,i,A,B,s,kind) in SHOTS:
        g=d*2**(k-i); C=(g**3*A-g*B)//3; r=r0+2**(k-i+1)*s; X=n-C-Q(r)
        N=Nval(R0,r0,h,d,i,A,B,s); L=3*d*4**i
        if N!=L*Fr(X,g): bad+=1
print("general shot formula: mismatches",bad)
def crit_class(c,kind):
    if c==0 or v2(c)>3: return None
    if kind=='112': return Q3(2*c)
    if kind=='114': return Q3(c) and c%8!=3
    return Q3(c)
def shot_ok(R0,r0,kk,shot):
    d,i,A,B,s,kind=shot; L=3*d*4**i; MODN=64*L
    k=kk+36; odd=3*d
    # representative h*: == 0 mod 2^40 and == 2^k mod 3d (valid for k >= 40 large; 2-adic terms vanish mod 2^(2i+6+...))
    hstar=next(x for x in range(0,2**40*odd,2**40) if (x-pow(2,k,odd))%odd==0)
    N=Nval(R0,r0,hstar,d,i,A,B,s)%MODN
    if N%L: return False
    return bool(crit_class((N//L)%64,kind))
def m344(R0,r0,gm,j,mod):
    num=(12*R0-155*gm*gm+11-j*(3*r0*r0+6*r0*gm*j+4*gm*gm*j*j-1))%(3*mod); return (num//3)%mod
tot=Counter(); residual={}
for kk in range(18):
    k=kk+36; g27=pow(2,k-2,27); hm3=pow(2,k,3); C=Counter(); res=[]
    for R0 in range(6,144,8):
        for r0 in range(0,1728,2):
            if (2*R0-r0*r0-r0*hm3)%3: continue
            m9=[m344(R0%9,r0%27,g27,j,9) for j in (1,2)]
            if any(x not in (0,6) for x in m9): C['344']+=1; continue
            hit=next((sh for sh in SHOTS if shot_ok(R0,r0,kk,sh)),None)
            if hit: C['d=%d i=%d'%(hit[0],hit[1])]+=1; continue
            C['uncertified']+=1; res.append((R0,r0,tuple(m9)))
    residual[kk]=res
    print(f"k == {kk:2d} mod 18: {dict(C)}" + (f"   first: (R0 mod 144, r0 mod 1728, (M1,M2) mod 9) = {res[:2]}" if res else ""))
import pickle; pickle.dump(residual,open('residual_union.pkl','wb'))
