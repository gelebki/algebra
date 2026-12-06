"""Interval (t = 1 mod 4) cell-level coverage: base (mod 4096) + rule 445 m = 1 mod 12 (m mod 3 from t,S mod 3, D mod 9;
m = 1 mod 4 and m != 1 mod 256 from the 2-adic state); worst case over D mod 9.  Optionally also 445_five (mod 5)."""
import numpy as np, collections
from gen4 import PC, shK4, bw
from gen5 import ROWS, cnt, base_mask
bv=np.arange(4096)
def Zmod9(j,dd,t3,s3,d9):
    h=2**dd
    return (3*s3 - j*(12*t3*t3+12*j*d9*t3+4*j*j*d9*d9-1) - 253*h**3*d9*d9 + 13*h)%9
# m = Z/(3h) mod 3: Z/3 mod 3 = (Z mod 9)/3, times h^{-1} mod 3 (h = 2^dd: inverse = h mod 3 since h^2=1)
def m3(j,dd,t3,s3,d9):
    z=Zmod9(j,dd,t3,s3,d9); assert z%3==0
    return ((z//3)*(2**dd%3))%3
P12=np.array([[c%(2**dd)==0 and (c>>dd)%4==1 and (c>>dd)%256!=1 for c in range(4096)] for dd in range(5)])
def sim(q):
    worst=None
    for d9 in (1,2,4,8,7,5):
        tot=0; base=0
        for tau in range(16):
            ws=bw(q,q+1,tau); w6=[(j,dd) for (rid,dd,j) in ws if rid==6]
            for r in ROWS:
                bm=base_mask(ws,r); base+=cnt[r]*9*int(bm.sum())
                for t3 in range(3):
                    for s3 in range(3):
                        u=bm.copy()
                        for j,dd in w6:
                            if m3(j,dd,t3,s3,d9)==1: u|=P12[dd][(bv+shK4(j,dd,6,r))%4096]
                        tot+=cnt[r]*int(u.sum())
        worst=tot if worst is None else min(worst,tot)
    den=16*9*4096*sum(cnt.values())
    return base/den, worst/den
for q in (310,311): print(q, sim(q))
