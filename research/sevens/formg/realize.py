"""Realize a symbolic adversary: n = Q(2t) + D*S with S = res (mod L) near the middle of the p-cell; replay
every scale of the list exactly (rules2.witnesses), then larger 3-powers b, one at a time."""
import sys
from fractions import Fraction as F
from rules2 import load_raw, witnesses, Q
raw=load_raw()
I=int(sys.argv[1]); t=int(sys.argv[2]); dmin=int(sys.argv[3]); res=int(sys.argv[4]); L=int(sys.argv[5])
bmax=int(sys.argv[6]); dlo=int(sys.argv[7]); dhi=int(sys.argv[8])
g=1<<I; D=1<<(I+dmin); q0=Q(2*t)
Smid=int((F(136)+F(1,128))*g**3-q0)//D
S=Smid-((Smid-res)%L); n=q0+D*S
B=600034713267865034226469569
print('n =',n,' n>B:',n>B,' n mod 4 =',n%4,' n/g^3 =',float(F(n,g**3)))
def scales_for(bm):
    return [(d,b) for b in range(bm+1) for d in range(dlo-2*b,dhi-b+1) if 2**(I+d)*3**b>=2**(I+dlo) and 2**(I+d)*3**b<=2**(I+dhi)]
lst=scales_for(bmax)
hits=[(d,b,witnesses(n,(1<<(I+d))*3**b,raw,'exact')) for d,b in lst]
print('list b<=%d: certifying scales:'%bmax,[(d,b,w[0][1]) for d,b,w in hits if w] or 'NONE')
for bb in range(bmax+1,bmax+9):
    new=[(d,b) for d,b in scales_for(bb) if b==bb]
    w=[(d,b,witnesses(n,(1<<(I+d))*3**b,raw,'exact')) for d,b in new]
    ok=[(d,b,x[0][1],x[0][0]) for d,b,x in w if x]
    print(f'  b={bb}: {len(new)} scales, certifying: {ok if ok else "none"}',flush=True)
    if ok: break
