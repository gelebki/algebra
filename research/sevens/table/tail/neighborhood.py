"""REPORT24 §3: the h = 2^60 miss as a certified family.
Menu (fixed, finite): d in {1,3,9}, i = 0..I, the 21 rows of shots.ROWS, every singleton s in Z (r >= 0), standard box
0 <= M <= m^3 g^2 (M > 0 for (3,4,4)), plus the REPORT18 extension for (1,2,2)-type rows (m^3 g^2 < M <= 1.5 m^3 g^2,
M' = M/2^s == 2 mod 4, M' !== 1 mod 3).  Odd singletons do not exist (4 !| n on the class).
Claim checked: for every target n = Q(r0) + h R0 with
   h = 2^k, k >= KMIN, k == k* mod PER,  r0 == r0* (mod W), R0 == R0* (mod W),  (nu, t) in BOX,
every menu shot is (i) not integral, (ii) outside its (extended) window or r < 0, or (iii) integral and in the window
with a quotient residue on which its criterion is false for every member.
Proof structure: geometry by exact rational interval bounds (monotone in nu and rho); residues from the exact
identity L*M = N(R0, r0, h, s) (integer polynomial), so M mod P = (N mod L*P)/L is a function of (R0, r0, h) mod L*P.
Usage: neighborhood.py I N b3 dnu dt   (dnu, dt as fractions like 1/1000000)"""
import sys
from fractions import Fraction as Fr
from shots import *
I=int(sys.argv[1]); NB=int(sys.argv[2]); B3=int(sys.argv[3]); DNU=Fr(sys.argv[4]); DT=Fr(sys.argv[5])
KSTAR=60; h0=1<<KSTAR
n0=2069062014389201055262519777682414630002857223679751566
r0s=1488277600439486316; R0s=1318083594854942206765778343768321936
nus=Fr(n0,h0**3); ts=Fr(r0s,2*h0)
P=2**NB*3**B3
import os
DSET=tuple(int(x) for x in os.environ.get('DSET','1,3,9').split(','))
LMAX=3*max(DSET)*4**I; W=LMAX*P
v2W=v2(W); w3=W>>v2W; PER=2*w3//3          # ord of 2 mod 3^a divides 2*3^(a-1)
KMIN=max(v2W, 2*I+20)
nu_lo,nu_hi=nus-DNU,nus+DNU; t_lo,t_hi=ts-DT,ts+DT
def crit_dead(row,c2,c3):
    """True if the row criterion is false for EVERY M with M == c2 mod 2^NB and M == c3 mod 3^B3"""
    t=row['t']
    if t==(3,4,4):
        if c2%4 in (1,2): return True
        # 3-adic: remove 9's while known
        x=c3; e=B3
        while e>=2 and x%9==0: x//=9; e-=2
        return e>=2 and x%9==6
    s=v2(t[0])
    if c2%(1<<s): return True
    vc=v2(c2)
    if vc>NB-3: return False                   # valuation not determined: undecided -> not dead
    return not row['P'](c2 if c2>0 else c2+2**NB)
def ext_dead(row,c2,c3):
    s=v2(row['t'][0])
    if c2%(1<<s): return True
    if NB>=s+2 and (c2>>s)%4!=2: return True
    # M' mod 3 = M * 2^{-s} mod 3
    return (c3*pow(2,-s,3))%3==1 if B3>=1 else False
def analyse(kphase):
    hW=pow(2,KMIN+((kphase-KMIN)%PER),W)       # h mod W for every k >= KMIN with k == kphase mod PER
    R0c=R0s%W; r0c=r0s%W
    stats=dict(geom_out=0,nonint=0,dead=0,ambiguous=[],alive=[])
    for d in DSET:
        for i in range(I+1):
            L=3*d*4**i
            gmin2=(d*2**(KMIN-i))**2
            for row in ROWS:
                m3=row['m']**3; is_ext=is122(row['t']); Wtop=Fr(3,2)*m3 if is_ext else m3
                X_lo=8**i*nu_lo/d**3-Fr(row['A'],3); X_hi=8**i*nu_hi/d**3-Fr(row['A'],3)
                if X_hi<0: stats['geom_out']+=1; continue
                # s-range: rho = (2^(i+1) t + 2 s)/d must satisfy rho^3/6 in [X_lo - Wtop - 1, X_hi + 1]
                import math
                rlo=(6*max(0.0,float(X_lo-Wtop-1)))**(1/3); rhi=(6*float(X_hi+1))**(1/3)
                s_lo=math.floor((rlo*d-float(2**(i+1)*t_hi))/2)-2; s_hi=math.ceil((rhi*d-float(2**(i+1)*t_lo))/2)+2
                s_lo=max(s_lo, math.floor(-float(2**(i+1)*t_hi)/2)-1)
                for s in range(s_lo,s_hi+1):
                    rho_lo=(2**(i+1)*t_lo+2*s)/d; rho_hi=(2**(i+1)*t_hi+2*s)/d
                    if rho_hi<0: stats['geom_out']+=1; continue
                    if rho_lo<0: stats['ambiguous'].append((d,i,row['name'],s,'r>=0 undecided')); continue
                    G_lo=X_lo-rho_hi**3/6
                    G_hi=X_hi-rho_lo**3/6+(Fr(row['B'],3)+rho_hi/6)/gmin2
                    if G_hi<0 or G_lo>Wtop: stats['geom_out']+=1; continue
                    inbox = G_lo>=0 and G_hi<=m3
                    inext = is_ext and G_lo>m3 and G_hi<=Wtop
                    # residues on the class
                    Nmod=Nval(R0c,r0c,hW,d,i,row['A'],row['B'],s)%(L*P)
                    if Nmod%L: stats['nonint']+=1; continue
                    c=Nmod//L; c2=c%2**NB; c3=c%3**B3
                    if inbox:
                        if crit_dead(row,c2,c3): stats['dead']+=1; continue
                        stats['alive'].append((d,i,row['name'],s,'box',float(G_lo),float(G_hi),c2,c3))
                    elif inext:
                        if ext_dead(row,c2,c3): stats['dead']+=1; continue
                        stats['alive'].append((d,i,row['name'],s,'ext',float(G_lo),float(G_hi),c2,c3))
                    else:
                        # straddles a window edge: dead if dead for every applicable criterion
                        dead=crit_dead(row,c2,c3) and (not is_ext or ext_dead(row,c2,c3))
                        if dead: stats['dead']+=1
                        else: stats['ambiguous'].append((d,i,row['name'],s,'edge',float(G_lo),float(G_hi),c2,c3))
    return stats
if __name__=="__main__":
    print(f"BOX: nu in {float(nus)} +- {DNU}, t in {float(ts)} +- {DT};  I={I}, P=2^{NB}*3^{B3}, W={W}, KMIN={KMIN}, PER={PER}")
    S=analyse(KSTAR)
    print(f"phase k == {KSTAR} mod {PER}: geometric-out {S['geom_out']}, non-integral {S['nonint']}, dead residue {S['dead']}, ambiguous {len(S['ambiguous'])}, ALIVE {len(S['alive'])}")
    for a in S['ambiguous'][:10]: print("   ambiguous:",a)
    for a in S['alive'][:10]: print("   ALIVE:",a)
    if len(sys.argv)<7: raise SystemExit
    holes=[ph for ph in range(PER) if (lambda S:not S['ambiguous'] and not S['alive'])(analyse(ph))]
    print(f"k-phases mod {PER} on which the same (r0, R0) class mod W is a certified menu hole: {len(holes)}/{PER}")
