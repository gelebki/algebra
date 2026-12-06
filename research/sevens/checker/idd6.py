import numpy as np, collections, sys
from export import WL, WU, S1, S3, CAP, CLS
from gen4 import cls4, PC
MOD=4096
bv=np.arange(MOD)
# class table for dd<=6: dd<=4 use cls4 on mu mod 256; dd=5,6 use mod-64 tests (CLS)
def okmask(rid,dd,c):
    if dd<=4: return PC[rid][dd][c]
    return (c%(2**dd)==0)&CLS[rid][(c>>dd)%64]
def wits(q,tau,maxdd):
    return [(rid,dd,j) for dd in range(maxdd+1) for rid in range(9) for j in range(64) if WL(q,tau,j,dd,rid) and WU(q,tau,j,dd,rid)]
def cov(ws,a):
    cv=np.zeros(MOD,bool)
    for rid,dd,j in ws:
        c=(bv+2731*S1[rid]*2**dd+4095*2731*j*(12*a*a+4095))%MOD
        cv|=okmask(rid,dd,c)
    return cv
maxdd=int(sys.argv[1])
tot=den=0
grp=collections.Counter((a*a)%1024 for a in range(1,MOD,4)); rep={}
for a in range(1,MOD,4): rep.setdefault((a*a)%1024,a)
for q in (310,311):
    for tau in range(16):
        ws=wits(q,tau,maxdd)
        tot+=sum(m*int(cov(ws,rep[r]).sum()) for r,m in grp.items()); den+=1024*MOD
print('maxdd',maxdd,'interval coverage',tot/den,'uncovered',den-tot)
