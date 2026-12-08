"""REPORT24 §4: one exact integer target in F that escapes the enlarged menu
  d in {1,3,9,27,81,243} U {p, 3p, 9p : p = 5,7,11,13} (and all products of these with 3^a <= 243),
  i <= 12, the 21 rows, standard box + REPORT18 extension, every singleton,
constructed from (a) a 3-adic subclass of F that the exact analysis leaves as a hole for d | 243, and (b) residues
n mod p outside Q(F_p) for p = 5,7,11,13 (CRT on R0), which kill every scale divisible by p (Lean:
template_not_integral).  Then checked DIRECTLY: every in-window shot evaluated exactly."""
import os, sys, random
os.environ['DSET']='1,3,9,27,81,243'
sys.argv=[sys.argv[0],'12','8','0','1/100000','1/100000']
exec(open('neighborhood.py').read().split('if __name__=="__main__":')[0])
WF=27*4**12*16
R0b,r0b=R0s,r0s
random.seed(7); found=None
for _ in range(400):
    a=random.randrange(27); b=random.randrange(27); kk=60+18*random.randrange(27)
    R0s=R0b+WF*a; r0s=r0b+WF*b
    S=analyse(kk)
    if not S['ambiguous'] and not S['alive']: found=(a,b,kk); break
a,b,kk=found
print(f"3-adic hole subclass for d | 243: R0 == R0* + {a} W_F, r0 == r0* + {b} W_F (mod 27 W_F), k == {kk} mod 486")
k=next(x for x in range(60,2000) if (x-kk)%486==0 and x>=200)    # a large scale in the phase
h=1<<k; Wd=W                                                     # class modulus for the d|243 analysis
import math
from fractions import Fraction as Fr
def build(k,PS):
    h=1<<k; M=Wd*math.prod(PS)
    r0=int(ts*2*h); r0+=(r0s-r0)%Wd
    for p in PS: pass
    R0=int(nus*h*h-Fr(Q(r0),h)); R0+=(R0s-R0)%Wd
    # adjust R0 by multiples of Wd so that n mod p is a non-value of Q mod p for each p
    for p in PS:
        Im={Q(x)%p for x in range(6*p)}
        for j in range(p):
            n=Q(r0)+h*(R0+j*Wd*math.prod(q for q in PS if q<p))
            if n%p not in Im: R0+=j*Wd*math.prod(q for q in PS if q<p); break
    n=Q(r0)+h*R0
    return n,r0,R0
PS=[5,7,11,13]
n,r0,R0=build(k,PS)
for p in PS:
    Im={Q(x)%p for x in range(6*p)}; assert n%p not in Im
assert abs(Fr(n,h**3)-nus)<=DNU and abs(Fr(r0,2*h)-ts)<=DT and n%4==2
print(f"k={k}: n = {n}\n r0 = {r0}\n R0 = {R0}\n n mod p for p=5,7,11,13: {[n%p for p in PS]} (non-values of Q mod p)")
# direct exact check
DS=sorted({d*e for d in (1,3,9,27,81,243) for e in [1]+PS})
from shots import shot, ROWS, is122, ext122
nu=Fr(n,h**3); t=Fr(r0,2*h); rmax=int(round((6*n)**(1/3)))+2
while Q(rmax)>n: rmax-=1
inwin=0; works=0; nonint=0
for d in DS:
    for i in range(13):
        step=1<<(k-i+1); smin=-(r0//step)
        for row in ROWS:
            X=8**i*nu/d**3-Fr(row['A'],3)
            if X<-1: continue
            rho_hi=(6*float(X+1))**(1/3)+1e-6; rho_lo=(6*max(0.0,float(X-Fr(3,2)*row['m']**3-1)))**(1/3)-1e-6
            for s in range(max(smin,int((rho_lo*d-float(2**(i+1)*t))//2)-1),min((rmax-r0)//step,int((rho_hi*d-float(2**(i+1)*t))//2)+1)+1):
                r,ok,M=shot(n,k,r0,R0,d,i,row,s)
                if not ok: nonint+=1; continue
                g=d*(h>>i); Wb=row['m']**3*g*g
                if (0<M if row['t']==(3,4,4) else 0<=M) and M<=Wb: inwin+=1; works+=row['P'](M)
                elif is122(row['t']) and Wb<M<=Wb*3//2: inwin+=1; works+=ext122(M,row['t'])
print(f"direct check over {len(DS)} scale factors d = {DS}: geometric candidates non-integral {nonint}, integral in-window {inwin}, WORKING {works}")
