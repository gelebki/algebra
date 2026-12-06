"""Realize the non-closed states of closure.log as actual n (i = 40, same n at every scale) and replay each on the
full exact menu: all raw frames, H = 2^(40+d) 3^b (d in [-14,3], b <= 6), all indices k (both parities)."""
import re, random
from fractions import Fraction as F
from rules2 import load_raw, witnesses, Q
full=load_raw(); I=40; g=1<<I; Dg=g//4; rng=random.Random(9); NPER=6
states=[]
for line in open('closure.log'):
    m=re.match(r"(\d+) box p ([\d.]+) theta ([\d.]+) t (\d+) S (\d+) -> \('(open|partial)'",line)
    if m: states.append((int(m[1]),F(m[2]),F(m[3]),int(m[4]),int(m[5]),m[6]))
tot=0; miss=[]
for idx,p,th,tr,sr,kind in states:
    p=F(p).limit_denominator(64); th=F(th).limit_denominator(64); got=0
    for _ in range(NPER):
        t=int(th*Dg)+rng.randrange(Dg//16); t+=(tr-t)%1024
        if t>=int((th+F(1,16))*Dg): t-=1024
        q0=Q(2*t); Slo=int(-(-(p*g**3-q0)//Dg)); S=Slo+((sr-Slo)%1024)+1024*rng.randrange(1000)
        n=q0+Dg*S; assert p*g**3<=n<(p+F(1,4))*g**3 and n%4==1
        hit=False
        for b in range(7):
            for d in range(-14,4):
                if witnesses(n,(1<<(I+d))*3**b,full,'exact'): hit=True; break
            if hit: break
        tot+=1
        if not hit: miss.append((idx,n))
        else: got+=1
    print(f'state {idx} ({kind}): realized {NPER}, full-menu witnesses for {got}',flush=True)
print(f'realized {tot} integers in the 25 non-closed states; full-menu misses: {len(miss)} {miss[:3]}')
