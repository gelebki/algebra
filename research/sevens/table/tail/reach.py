"""REPORT24 §3: reachability of the certified family at large scales, with explicit members checked DIRECTLY
(exact quotients, independent of the residue/interval proof) against the menu d in {1,3,9}, i <= 12, all rows,
standard box + REPORT18 extension."""
import io, contextlib, math
from fractions import Fraction as Fr
from shots import *
nus=Fr(2069062014389201055262519777682414630002857223679751566,2**180); ts=Fr(1488277600439486316,2**61)
r0s=1488277600439486316; R0s=1318083594854942206765778343768321936
W=27*4**12*16; DNU=DT=Fr(1,100000)
ENDPOINT=4962545917459763548345479408217967022324565755; LEAN=27548634627361340462
def member(k,jr=0,jR=0):
    h=1<<k
    r0=int(ts*2*h); r0+= (r0s-r0)%W; r0+=jr*W
    R0=int(nus*h*h-Fr(Q(r0),h)); R0+=(R0s-R0)%W; R0+=jR*W
    n=Q(r0)+h*R0
    assert abs(Fr(n,h**3)-nus)<=DNU and abs(Fr(r0,2*h)-ts)<=DT and r0%2==0 and 0<=r0<2*h
    return n,r0,R0
def check(n,k,r0,R0,I=12):
    h=1<<k; nu=Fr(n,h**3); t=Fr(r0,2*h); rmax=int(round((6*n)**(1/3)))+2
    while Q(rmax)>n: rmax-=1
    works=0; inbox=0
    for d in (1,3,9):
        for i in range(I+1):
            step=1<<(k-i+1); smin=-(r0//step)
            for row in ROWS:
                X=8**i*nu/d**3-Fr(row['A'],3)
                if X<-1: continue
                rho_hi=(6*float(X+1))**(1/3)+1e-6; rho_lo=(6*max(0.0,float(X-Fr(3,2)*row['m']**3-1)))**(1/3)-1e-6
                for s in range(max(smin,int((rho_lo*d-float(2**(i+1)*t))//2)-1),min((rmax-r0)//step,int((rho_hi*d-float(2**(i+1)*t))//2)+1)+1):
                    r,ok,M=shot(n,k,r0,R0,d,i,row,s)
                    if not ok: continue
                    g=d*(h>>i); Wb=row['m']**3*g*g
                    if (0<M if row['t']==(3,4,4) else 0<=M) and M<=Wb:
                        inbox+=1; works+=row['P'](M)
                    elif is122(row['t']) and Wb<M<=Wb*3//2:
                        inbox+=1; works+=ext122(M,row['t'])
    return inbox,works
print(f"family modulus W = {W};  box nu*+-{DNU}, t*+-{DT}; k == 6 mod 18, k >= 44")
for k in range(44,44+18*12):
    if k%18!=6: continue
    h=1<<k
    nr=math.floor(4*h*DT/W)-1; nR=math.floor(2*h*h*DNU/W)-1
    line=f"k={k}: guaranteed members >= {max(nr,0)} x {max(nR,0)}"
    if nr>=1 and nR>=1:
        for (jr,jR) in ((0,0),(nr//4,nR//4),(-(nr//4),-(nR//4))):
            n,r0,R0=member(k,jr,jR); ib,wk=check(n,k,r0,R0)
            line+=f" | member n~{float(n):.3e} (>{'endpoint' if n>ENDPOINT else 'NOT endpoint'}), n mod 4={n%4}: in-window shots {ib}, working {wk}"
    print(line)
k=222; n,r0,R0=member(k)
print(f"\nexplicit member at k={k}:\n  r0 = {r0}\n  R0 = {R0}\n  n  = {n}")
