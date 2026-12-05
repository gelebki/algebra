"""Guaranteed (limit) fraction of original n in the band [50 g^3, 400 g^3) covered by a fixed list of dyadic scales
H = 2^(i+d), d in [D1, D2], with frames whose forced modulus is a power of two (K in {1, 64}).
State of n (as g -> infinity, n uniform in the band):  p = n/g^3 in [50,400), theta = t/D in [0,1) (t = even root mod
D = 2^(i+D1)), and residues t mod 2^A, S mod 2^A (n = Q(2t) + D S), asymptotically uniform and independent.
For large i (D = 0 mod 2^A, H^2 = 0 mod 2^A):  U_j = j(12t^2-1)/3,  R0/D = -h*sum(c)/3  (mod 2^A),  h = 2^(d-D1).
Triple (d, frame, j) certifies the state iff
   window: r/H^3 = (p - (4/3) delta^3 (theta+j)^3)/rho^3 in [sum c^3/3 + eps, sum c^3/3 + cmin^3 - eps] for the whole box
           (delta = 2^D1, rho = 2^d; eps absorbs the O(g^-2) terms),
   residue: S = U_j + R0/D + h*m with m mod 64 forced and Legendre-safe (fixed precision 64).
Lower bound = sum over boxes of area * (covered residue pairs)/(2^A * 2^A), divided by 350.  Overlaps are counted once.
Not a Lean statement: the limit/equidistribution step is a paper argument."""
import sys, numpy as np
from fractions import Fraction as F
from functools import lru_cache
from rules2 import load_raw
from rulecert import safe_class, v2
D1=int(sys.argv[1]); D2=int(sys.argv[2]); DP=F(1,int(sys.argv[3])); DT=F(1,int(sys.argv[4]))
raw=[r for r in load_raw() if r['K'] in (1,64)]
A=(D2-D1)+6; MA=1<<A; inv3=pow(3,-1,MA); EPS=F(1,10**6)
tt=np.arange(MA,dtype=np.int64)
U1=((12*tt*tt-1)%MA*inv3)%MA          # U_j = j*U1 (mod 2^A)
ALLOW={}
for fi,fr in enumerate(raw):
    am=[m0 for m0 in range(64) if (fr['lam']*m0)%fr['K'] in fr['forced'] and safe_class(fr['f']*m0,v2(fr['f']*64))]
    for d in range(D1,D2+1):
        h=1<<(d-D1); a=np.zeros(MA,bool)
        for m0 in am:
            a[(h*np.arange(m0,MA//h,64))%MA]=True if h*64<=MA else False
        ALLOW[(fi,d)]=a
delta=F(1)*2**D1
@lru_cache(maxsize=None)
def coverage(active):
    mask=np.zeros((MA,MA),bool)
    for (fi,d,j) in active:
        fr=raw[fi]; h=1<<(d-D1)
        R0D=(-h*sum(fr['c'])*inv3)%MA
        base=(j*U1+R0D)%MA
        a=ALLOW[(fi,d)]
        idx=(np.arange(MA)[None,:]-base[:,None])%MA
        mask|=a[idx]
    return mask.mean()
tot=F(0); p=F(50); rows=[]
while p<400:
    p1=p+DP; band=F(0); th=F(0)
    while th<1:
        th1=th+DT; act=[]
        for d in range(D1,D2+1):
            rho3=F(8)**d if d>=0 else F(1,8**(-d))
            for fi,fr in enumerate(raw):
                lo=F(sum(x**3 for x in fr['c']),3)+EPS; hi=lo+fr['cmin']**3-2*EPS
                for j in range(0,64):
                    q0=F(4,3)*delta**3*(th+j)**3; q1=F(4,3)*delta**3*(th1+j)**3
                    if q0>p1: break
                    xlo=(p-q1)/rho3; xhi=(p1-q0)/rho3
                    if xlo>=lo and xhi<=hi: act.append((fi,d,j))
        band+=DT*F(coverage(frozenset(act))).limit_denominator(1<<40)
        th=th1
    rows.append((float(p),float(band))); tot+=DP*band; p=p1
print(f'dyadic scales d in [{D1},{D2}], frames K in {{1,64}}: {len(raw)}; residue modulus 2^{A}; grid p/{int(1/DP)}, theta/{int(1/DT)}')
print('guaranteed limit fraction of the band [50,400) g^3 covered:', float(tot/350), '  (exact rational lower bound', tot/350 if tot.denominator<10**12 else 'large', ')')
worst=sorted(rows,key=lambda x:x[1])[:5]
print('worst p-strips (p, covered fraction over theta and residues):',[(a,round(b,4)) for a,b in worst])
