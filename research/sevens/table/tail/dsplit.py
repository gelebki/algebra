"""REPORT24 §4 (exploration of a NAMED menu change, not part of the certified hole): add odd scale factors d to the
menu and split the certified family by the residues that the new integrality conditions read.
Geometry: exact interval bounds on BOX (as neighborhood.py), computed once per shot.
Residues: for a subclass fixed by (R0, r0, h) mod Wd (Wd = W * prod of new primes), every candidate shot's
integrality and M mod 16 (and mod 9) are exact (L*M = N polynomial).  The family subclasses are equidistributed in
(R0, r0) mod p (CRT; the family's own modulus W is coprime to p), and h mod p runs through <2> as k varies.
Usage: dsplit.py D   (menu d in {1,3,9} U {odd d <= D})"""
import sys, math, itertools
from fractions import Fraction as Fr
sys.argv=[sys.argv[0],'12','4','0','1/100000','1/100000']+sys.argv[1:]
exec(open('neighborhood.py').read().split('def analyse')[0])
from shots import Nval
D=int(sys.argv[6]); NS=int(sys.argv[7]) if len(sys.argv)>7 else 4000
DS=sorted(set([1,3,9]+list(range(5,D+1,2))))
def geom():
    out=[]
    for d in DS:
        for i in range(I+1):
            gmin2=(d*2**(KMIN-i))**2
            for row in ROWS:
                m3=row['m']**3; is_ext=is122(row['t']); Wtop=Fr(3,2)*m3 if is_ext else m3
                X_lo=8**i*nu_lo/d**3-Fr(row['A'],3); X_hi=8**i*nu_hi/d**3-Fr(row['A'],3)
                if X_hi<0: continue
                rlo=(6*max(0.0,float(X_lo-Wtop-1)))**(1/3); rhi=(6*float(X_hi+1))**(1/3)
                s_lo=max(math.floor((rlo*d-float(2**(i+1)*t_hi))/2)-2, math.floor(-float(2**(i+1)*t_hi)/2)-1)
                s_hi=math.ceil((rhi*d-float(2**(i+1)*t_lo))/2)+2
                for s in range(s_lo,s_hi+1):
                    rho_lo=(2**(i+1)*t_lo+2*s)/d; rho_hi=(2**(i+1)*t_hi+2*s)/d
                    if rho_hi<0: continue
                    if rho_lo<0: out.append((d,i,row,s,'edge')); continue
                    G_lo=X_lo-rho_hi**3/6; G_hi=X_hi-rho_lo**3/6+(Fr(row['B'],3)+rho_hi/6)/gmin2
                    if G_hi<0 or G_lo>Wtop: continue
                    st='box' if (G_lo>=0 and G_hi<=m3) else ('ext' if is_ext and G_lo>m3 and G_hi<=Wtop else 'edge')
                    out.append((d,i,row,s,st))
    return out
SH=geom()
primes=sorted({p for d in DS for p in range(5,d+1) if d%p==0 and all(p%q for q in range(2,p))})
PP=math.prod(primes); B3=2
P2=2**NB; P3=9
def status(sh,R0,r0,hh,mod):
    d,i,row,s,st=sh; L=3*d*4**i
    Nm=Nval(R0,r0,hh,d,i,row['A'],row['B'],s)%(L*P2*P3)
    if Nm%L: return 'nonint'
    c=Nm//L; c2=c%P2; c3=c%P3
    if st=='box': return 'dead' if crit_dead(row,c2,c3) else 'pass'
    if st=='ext': return 'dead' if ext_dead(row,c2,c3) else 'pass'
    dead=crit_dead(row,c2,c3) and (not is122(row['t']) or ext_dead(row,c2,c3))
    return 'dead' if dead else 'edge'
# base class residues
B3=2; NB=4
WW=W*9*PP                       # enough: N mod L*16*9 with L | 3*81*4^I... (W already has 3*9*4^I*16)
R0b=R0s; r0b=r0s
ordp=math.lcm(*[next(e for e in range(1,p) if pow(2,e,p)==1) for p in primes]) if primes else 1
import random
def subclasses():
    # residues mod PP of (R0, r0) free; h mod PP: 2^k with k == 60 mod 18 and k mod ordp free -> k mod lcm(18,ordp)
    per=math.lcm(18,ordp)
    ks=[kk for kk in range(KMIN,KMIN+per) if (kk-60)%18==0]
    return ks
ks=subclasses()
tot=0; holes=0; edges=0
from collections import Counter
fix=Counter()
exhaustive = PP**2*len(ks) <= 200000
it = itertools.product(range(PP),range(PP),ks) if exhaustive else ((random.randrange(PP),random.randrange(PP),random.choice(ks)) for _ in range(NS))
random.seed(1)
for (a,b,kk) in it:
    # CRT: R0 == R0s mod W*9, == a mod PP ; same for r0
    M1=W*9
    R0=R0s%M1+M1*(((a-R0s)*pow(M1,-1,PP))%PP) if PP>1 else R0s
    r0=r0s%M1+M1*(((b-r0s)*pow(M1,-1,PP))%PP) if PP>1 else r0s
    hh=pow(2,kk,WW*16)
    tot+=1
    sts=[status(sh,R0,r0,hh,WW) for sh in SH]
    if 'pass' in sts:
        fix[next((sh[0],sh[1],sh[2]['name'],sh[3]) for sh,x in zip(SH,sts) if x=='pass')]+=1
    elif 'edge' in sts: edges+=1
    else: holes+=1
print(f"menu d in {DS}; new primes {primes}; geometric candidate shots {len(SH)} (edge {sum(1 for x in SH if x[4]=='edge')})")
print(f"subclasses {'(exhaustive)' if exhaustive else '(random sample)'} {tot}: still certified holes {holes} ({holes/tot:.4f}), undecided (edge) {edges}, repaired {tot-holes-edges}")
print("first repairing shot (d,i,row,s):",fix.most_common(8))
