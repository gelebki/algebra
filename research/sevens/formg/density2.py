"""Exact replay of density.py: exact rationals (delta = 1/2^(-D1)), integer popcounts, numerator/denominator as integers.
Counting (paper, verified below at i = 16): g = 2^i, D = g/4, n = Q(2t) + D*S, 0 <= t < D.  For i >= 16 each theta-bin
(width 1/16) holds D/16 consecutive t (a multiple of 2^A, A = 10), and for fixed t each p-bin (width 1/4) holds exactly
g^2 consecutive S (a multiple of 2^A).  Hence every residue pair (t mod 2^A, S mod 2^A) has weight (D/16)*g^2/2^(2A)
in every box, and   #covered n in the band >= sum_boxes popcount(box) * (D/16) * g^2 / 2^20   exactly.
Option EXT144: the (1,4,4) frame from I with the class m = 0 (mod 4) and the improved cap m <= 3H^2.
Option CHECK: validate the residue/window model against actual integers at i = 16 on random boxes."""
import sys, random, numpy as np
from fractions import Fraction as F
from functools import lru_cache
from rules2 import load_raw, Q, R0
from rulecert import safe_class, v2, exc
D1,D2=-2,2; PB=4; TB=16; A=(D2-D1)+6; MA=1<<A; inv3=pow(3,-1,MA); EPS=F(1,10**6)
EXT='EXT144' in sys.argv; CHECK='CHECK' in sys.argv
raw=[r for r in load_raw() if r['K'] in (1,64)]
frames=[dict(c=r['c'],lam=r['lam'],K=r['K'],forced=r['forced'],f=r['f'],cap=r['cmin']**3,name=r['name']) for r in raw]
if EXT:
    frames.append(dict(c=(1,4,4),lam=1,K=4,forced={0},f=1,cap=3,name='(1,4,4) m=0 mod 4, cap 3H^2'))
tt=np.arange(MA,dtype=np.int64); U1=((12*tt*tt-1)%MA*inv3)%MA
ALLOW={}
for fi,fr in enumerate(frames):
    Mp=64 if fr['K'] in (1,4,64) else None
    am=[m0 for m0 in range(Mp) if (fr['lam']*m0)%fr['K'] in fr['forced'] and safe_class(fr['f']*m0,v2(fr['f']*Mp))]
    for d in range(D1,D2+1):
        h=1<<(d-D1); a=np.zeros(MA,bool)
        for m0 in am: a[(h*np.arange(m0,MA//h,64))%MA]=True
        ALLOW[(fi,d)]=a
delta=F(1,2**(-D1))
def active(p,p1,th,th1):
    act=[]
    for d in range(D1,D2+1):
        rho3=F(8)**d if d>=0 else F(1,8**(-d))
        for fi,fr in enumerate(frames):
            lo=F(sum(x**3 for x in fr['c']),3)+EPS; hi=F(sum(x**3 for x in fr['c']),3)+fr['cap']-EPS
            for j in range(64):
                q0=F(4,3)*delta**3*(th+j)**3; q1=F(4,3)*delta**3*(th1+j)**3
                if q0>p1: break
                if (p-q1)/rho3>=lo and (p1-q0)/rho3<=hi: act.append((fi,d,j))
    return tuple(act)
@lru_cache(maxsize=None)
def cover_mask(act):
    mask=np.zeros((MA,MA),bool)
    for (fi,d,j) in act:
        fr=frames[fi]; h=1<<(d-D1)
        base=(j*U1+(-h*sum(fr['c'])*inv3)%MA)%MA
        mask|=ALLOW[(fi,d)][(np.arange(MA)[None,:]-base[:,None])%MA]
    return mask
num=0; boxes=0; strips=[]
p=F(50)
while p<400:
    p1=p+F(1,PB); s=0; th=F(0)
    while th<1:
        th1=th+F(1,TB); c=int(cover_mask(active(p,p1,th,th1)).sum()); s+=c; num+=c; boxes+=1; th=th1
    strips.append((p,s)); p=p1
den=boxes*MA*MA
print(f'menu: dyadic d in [{D1},{D2}], {len(frames)} frames{" (+ (1,4,4) cap-3 extension)" if EXT else ""}; boxes {boxes}')
print(f'covered residue-box pairs: {num} / {den}  =  {F(num,den)}  ~ {num/den:.6f}')
print('  per n:  covered >= num * (D/16) g^2 / 2^20  =  (num/den) * 350 g^3')
w=sorted(strips,key=lambda x:x[1])[:6]
print('weakest p-strips:',[(float(a),round(b/(TB*MA*MA),4)) for a,b in w])
np.save('density2_strips%s.npy'%('_ext' if EXT else ''),np.array([[float(a),b] for a,b in strips]))
if CHECK:
    I=16; g=1<<I; D=g//4; rng=random.Random(7); bad=0; tested=0
    raw_by={fi:fr for fi,fr in enumerate(frames)}
    for _ in range(40):
        pk=rng.randrange(0,1400); tk=rng.randrange(TB)
        p=F(50)+F(pk,PB); th=F(tk,TB); act=active(p,p+F(1,PB),th,th+F(1,TB)); mask=cover_mask(act)
        for _ in range(25):
            t=rng.randrange(int(th*D),int((th+F(1,TB))*D)); q0=Q(2*t)
            Slo=-(-(p*g**3-q0)//D); Shi=((p+F(1,PB))*g**3-q0-1)//D
            S=rng.randrange(int(Slo),int(Shi)+1); n=q0+D*S; assert p*g**3<=n<(p+F(1,PB))*g**3
            actual=False
            for (fi,d,j) in act:
                fr=frames[fi]; H=(1<<(I+d)); k=2*(t+j*D); rr=n-Q(k)-R0(fr['c'],H)
                if rr%H: continue
                m=rr//H
                assert 0<=m<=fr['cap']*H*H, 'window model violated'
                if (fr['lam']*m)%fr['K'] in fr['forced'] and safe_class(fr['f']*(m%64),v2(fr['f']*64)) and not exc(fr['f']*m):
                    actual=True; break
            tested+=1; bad+=(actual!=bool(mask[t%MA,S%MA]))
    print(f'finite-g check at i=16: {tested} actual (t,S) in random boxes; model vs exact disagreements: {bad}')
