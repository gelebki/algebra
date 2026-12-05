"""Weak strip: for boxes with p in [P0,P1), list uncovered residue pairs of the density2 model (with the (1,4,4)
extension), group them by n mod 4 and by (t mod 4, S mod 8), realize samples as actual n at i = 40 (same n for
every scale), and replay against the full exact menu (all raw frames, 3-smooth scales 2^(i+d) 3^b, b <= 6)."""
import sys, random
from fractions import Fraction as F
sys.argv=[sys.argv[0],'EXT144']+sys.argv[1:]
src=open('density2.py').read().split('num=0; boxes=0')[0]
exec(src)
from collections import Counter
from rules2 import load_raw as LR, witnesses
full=LR()
P0=F(sys.argv[2]); P1=F(sys.argv[3]); NS=int(sys.argv[4])
I=40; g=1<<I; Dg=g//4; rng=random.Random(1)
pat=Counter(); nmod=Counter(); tot=0; unc=0; samples=[]
p=P0
while p<P1:
    th=F(0)
    while th<1:
        mask=cover_mask(active(p,p+F(1,PB),th,th+F(1,TB)))
        ts,ss=np.nonzero(~mask); tot+=MA*MA; unc+=len(ts)
        for a,b in zip(ts[:2000],ss[:2000]): pat[(int(a)%4,int(b)%8)]+=1
        if len(ts): samples.append((p,th,ts,ss))
        th+=F(1,TB)
    p+=F(1,PB)
print(f'strip [{float(P0)},{float(P1)}): uncovered fraction {unc/tot:.4f}')
print('most frequent uncovered (t mod 4, S mod 8):',pat.most_common(8))
res=Counter(); RESC=Counter()
for _ in range(NS):
    p,th,ts,ss=samples[rng.randrange(len(samples))]; k=rng.randrange(len(ts)); tr,sr=int(ts[k]),int(ss[k])
    t=int(th*Dg)+rng.randrange(Dg//16); t+= (tr-t)%MA
    if t>=int((th+F(1,TB))*Dg): t-=MA
    q0=Q(2*t); Slo=int(-(-(p*g**3-q0)//Dg)); S=Slo+((sr-Slo)%MA)+MA*rng.randrange(1000)
    n=q0+Dg*S; assert p*g**3<=n<(p+F(1,PB))*g**3 and t%MA==tr and S%MA==sr
    hit=None
    for b in range(0,7):
        for d in range(-14,4):
            H=(1<<(I+d))*3**b
            w=witnesses(n,H,full,'exact')
            if w: hit=(d,b,w[0][1]); break
        if hit: break
    res[('n%4='+str(n%4), 'full-menu hit' if hit else 'FULL-MENU MISS')]+=1
    if hit: RESC[(hit[0],hit[1],hit[2])]+=1
    if not hit: print('   full-menu miss n =',n)
print('realized uncovered pairs, replayed on the full exact menu:',dict(res))
print('rescuing (d,b,frame):',RESC.most_common(10))
