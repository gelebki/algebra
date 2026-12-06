"""Prime quotients in the gap s/D^2 in (234, 282.4), D = 64*2^21: every mixed-triple slot with H | 3D,
envelope 0 <= m <= S3 H^2; classify: proved-rule, local-impossible, witness (bounded), undecided."""
import random, sys
from sympy import isprime, nextprime
from stage4 import TRIPLES, local_ok, search
from fractions import Fraction as F
def nonexc(N):
    if N==0: return True
    while N%4==0: N//=4
    return N%8!=7
PROVED={(1,1,1):lambda m,H:(m<=H*H and nonexc(m)) or (5*m<=6*H*H and m%3!=1 and nonexc(m)),
 (1,1,5):lambda m,H:m<=H*H and nonexc(5*m),(1,4,4):lambda m,H:(m<=H*H and m%4 in(0,1) and nonexc(m)) or (m<=3*H*H and m%4==0 and nonexc(m)),
 (2,2,5):lambda m,H:m<=8*H*H and m%8==7,(2,5,8):lambda m,H:m<=8*H*H and m%8==7,
 (4,4,5):lambda m,H:m<=64*H*H and ((m%4==0 and nonexc(5*m)) or (m%12==1 and m>1) or m%20==5 or m%36==9),
 (1,1,2):lambda m,H:(m<=H*H and nonexc(2*m)) or (2*m<=3*H*H and m%2==0 and nonexc(2*m)),
 (1,2,2):lambda m,H:(m<=H*H and nonexc(m)) or (m<=3*H*H and m%4 in (0,3) and nonexc(m)) or (m<=2*H*H and m%24==2),
 (4,5,5):lambda m,H:m<=64*H*H and m%4==0 and m%5 in (0,1,4) and nonexc(m),(2,3,6):lambda m,H:m<=8*H*H and m%3!=1 and nonexc(m)}
a=21; D=64*2**a; rng=random.Random(11); N=int(sys.argv[1])
Hs=[D>>u for u in range(0,6)]+[3*D>>u for u in range(0,6)]
for _ in range(N):
    s=nextprime(rng.randrange(int(F(234)*D*D),int(F(2824,10)*D*D)))
    r=D*s; res=[]
    for c in TRIPLES:
        S3=sum(x**3 for x in c); S1=sum(c)
        for H in Hs:
            num=3*r+S1*H-S3*H**3
            if num<0 or num%(3*H): continue
            m=num//(3*H)
            if m>S3*H*H: continue
            if PROVED[c](m,H): res.append((c,F(H,D),'proved')); continue
            q=local_ok(c,m)
            if q: res.append((c,F(H,D),f'impossible mod {q}')); continue
            v=search(c,m,H,300,rng)
            res.append((c,F(H,D),'witness' if v else 'undecided',round(m/H**2,2), m%8))
    print(f's/D^2={s/D**2:.2f}', [(x[0],str(x[1]),*x[2:]) for x in res], flush=True)
