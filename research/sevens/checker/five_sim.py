"""Cell-level gain of rule 445_five (m = 5 mod 20) on top of the mod-4096 checker:
extra dimension (t mod 5, S mod 5), worst case over D mod 5."""
import numpy as np, collections, sys
from export import WL, WU, S1, S3
from gen4 import PC, ROWS, MULT, shK4
bv=np.arange(4096)
def wl(q0,q1,tau): return [(rid,dd,j) for dd in range(5) for rid in range(9) for j in range(64) if WL(q0,tau,j,dd,rid) and WU(q1-1,tau,j,dd,rid)]
def cell(q,tau,rows_a,interval):
    ws=wl(q,q+1,tau); w6=[w for w in ws if w[0]==6]
    best=None
    for D5 in (1,2,3,4):
        tot=0; base=0
        for a,mult in rows_a:
            r=(a*a)%1024
            cov=np.zeros(4096,bool)
            for rid,dd,j in ws: cov|=PC[rid][dd][(bv+shK4(j,dd,rid,r))%4096]
            base+=mult*25*int(cov.sum())
            # candidate O5 bits: mu%4==1 for rule-6 witnesses
            extra=np.zeros((25,4096),bool)
            for rid,dd,j in w6:
                c=(bv+shK4(j,dd,rid,r))%4096
                ok=(c%(2**dd)==0)&(((c>>dd)%4)==1)
                h=2**dd
                for t5 in range(5):
                    for s5 in range(5):
                        Z=(3*s5 - j*(12*t5*t5+12*j*D5*t5+4*j*j*D5*D5-1) - S3[6]*h**3*D5*D5 + S1[6]*h)%5
                        if Z==0: extra[t5*5+s5]|=ok   # m = Z/(3h) = 0 mod 5
            tot+=mult*int((cov[None,:]|extra).sum())
        best=tot if best is None else min(best,tot)
    return base,best
if __name__=='__main__':
    which=sys.argv[1]
    if which=='interval':
        rows=collections.Counter((a*a)%1024 for a in range(1,4096,4)); rep={}
        for a in range(1,4096,4): rep.setdefault((a*a)%1024,a)
        rows_a=[(rep[r],m) for r,m in rows.items()]; qs=(310,311)
    else:
        rows=collections.Counter((a*a)%1024 for a in range(4096)); rep={}
        for a in range(4096): rep.setdefault((a*a)%1024,a)
        rows_a=[(rep[r],m) for r,m in rows.items()]; qs=range(0,1400,int(which))
    B=T=0; den=0
    for q in qs:
        for tau in range(16):
            b,t=cell(q,tau,rows_a,which=='interval'); B+=b; T+=t
            den+=25*4096*sum(m for _,m in rows_a)
    print(which,'base',B/den,'with 445_five (worst D mod 5)',T/den,'gain',(T-B)/den)
