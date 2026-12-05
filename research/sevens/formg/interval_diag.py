"""Diagnose the candidate interval p in [P0,P1), n = R (mod 4) (= t mod 4).  For uncovered model states, realize n
(i = 40, same n at every scale) and classify the first full-menu rescue:
  STRADDLE  rescuing triple (d,frame,j) is in the model menu, but its window does not hold on the whole box;
  PRECISION it is in the model menu and in window, but the fixed-precision class certificate rejected it;
  OUTSIDE   rescue needs a frame (K not in {1,64}), a 3-smooth scale (b > 0) or d outside [-2,2], or an odd index;
  MISS      no witness in the full menu (all raw frames, H = 2^(i+d) 3^b, d in [-14,3], b <= 6, all indices)."""
import sys, random
from fractions import Fraction as F
sys.argv=[sys.argv[0],'EXT144']+sys.argv[1:]
src=open('density2.py').read().split('num=0; boxes=0')[0]
exec(src)
from collections import Counter
from rules2 import load_raw as LR, witnesses
full=LR()
P0=F(sys.argv[2]); P1=F(sys.argv[3]); R=int(sys.argv[4]); NS=int(sys.argv[5])
I=40; g=1<<I; Dg=g//4; rng=random.Random(5)
boxes=[]; p=P0
while p<P1:
    th=F(0)
    while th<1:
        act=active(p,p+F(1,PB),th,th+F(1,TB)); mask=cover_mask(act)
        ts,ss=np.nonzero(~mask[R::4]); ts=ts*4+R
        boxes.append((p,th,act,ts,ss,1-mask[R::4].mean())); th+=F(1,TB)
    p+=F(1,PB)
print('box complements (class %d):'%R,sorted(round(b[5],4) for b in boxes)[-5:])
cls=Counter(); rescue=Counter(); misses=[]
for _ in range(NS):
    p,th,act,ts,ss,_c=boxes[rng.randrange(len(boxes))]
    if len(ts)==0: continue
    k=rng.randrange(len(ts)); tr,sr=int(ts[k]),int(ss[k])
    t=int(th*Dg)+rng.randrange(Dg//16); t+=(tr-t)%MA
    if t>=int((th+F(1,TB))*Dg): t-=MA
    q0=Q(2*t); Slo=int(-(-(p*g**3-q0)//Dg)); S=Slo+((sr-Slo)%MA)+MA*rng.randrange(1000)
    n=q0+Dg*S; assert p*g**3<=n<(p+F(1,PB))*g**3 and n%4==R
    hit=None
    for b in range(0,7):
        for d in range(-14,4):
            H=(1<<(I+d))*3**b
            for kk,name,m in witnesses(n,H,full,'exact',first=False):
                hit=(d,b,name,kk,m); break
            if hit: break
        if hit: break
    if not hit: cls['MISS']+=1; misses.append(n); continue
    d,b,name,kk,m=hit
    fr_idx=[fi for fi,fr in enumerate(frames) if fr['name']==name]
    jj=(kk//2-t)//Dg if kk%2==0 and (kk//2-t)%Dg==0 else None
    if b==0 and D1<=d<=D2 and fr_idx and jj is not None:
        if any((fi,d,jj) in act for fi in fr_idx): cls['PRECISION']+=1
        else: cls['STRADDLE']+=1
    else: cls['OUTSIDE']+=1; rescue[(d,b,name.split(' lam')[0],'odd' if kk%2 else 'even')]+=1
print('classification of realized uncovered states:',dict(cls))
print('OUTSIDE rescues (d,b,frame,parity):',rescue.most_common(8))
if misses: print('full-menu misses:',misses[:3])
