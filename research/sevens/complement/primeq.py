"""Scales at prime quotients: H | 3D.  For each mixed triple (provable cap, envelope cap S3) and rho = H/D, the
s/D^2 window [rho^3 S3/3, rho^3 (S3/3 + cap)] intersected with [187.5, 375]."""
from fractions import Fraction as F
RULES={'(1,1,5) cap1':((1,1,5),1),'(1,4,4) cap1/3':((1,4,4),3),'(2,2,5) cap8':((2,2,5),8),'(2,5,8) cap8':((2,5,8),8),
 '(4,4,5) cap64':((4,4,5),64),'(1,1,2) cap1.5':((1,1,2),F(3,2)),'(1,2,2) cap3':((1,2,2),3),'(4,5,5) cap64':((4,5,5),64),
 '(2,3,6) cap8':((2,3,6),8),'(1,1,1) cap1.2':((1,1,1),F(6,5))}
def rhos(c0):
    out=set()
    # H | 3D, D = c0 2^a: rho = H/D = 3^v 2^u / (c0's 3-part) with u in range
    p3=0; c=c0
    while c%3==0: c//=3; p3+=1
    for v in range(0,p3+2):
        for u in range(-8,4):
            out.add(F(3**v,3**p3)*F(2)**u)
    return sorted(out)
for c0 in (64,81):
    print('c =',c0)
    for name,(c,cap) in RULES.items():
        S3=sum(t**3 for t in c)
        for rho in rhos(c0):
            lo=rho**3*F(S3,3); hi=rho**3*(F(S3,3)+cap); hiE=rho**3*(F(S3,3)+S3)
            a=max(lo,F(375,2)); b=min(hi,375); bE=min(hiE,375)
            if a<bE:
                print(f'  {name:16s} rho={str(rho):6s} provable [{float(a):.1f},{float(b):.1f}]' if a<b else f'  {name:16s} rho={str(rho):6s} provable none',
                      f' envelope [{float(a):.1f},{float(bE):.1f}]')
