"""Exporter mirroring Lean exactly (BoxSound.lean / CheckRules.lean): integer window tests WL/WU, residue test resOK
with resC = (b + 683*sum1*2^dd + 1023*683*j*(12a^2+1023)) mod 1024, class tests rCls.  Strips q = 0..1399
(p in [50+q/4, 50+(q+1)/4)), theta-bins tau = 0..15, rows = a^2 mod 256 (44 rows, multiplicities among a mod 1024).
Covered count of (a,b) pairs per box; total fraction = sum / (1400*16*1024^2)."""
import sys, numpy as np, pickle
S3=[3,127,129,129,141,645,253,10,17]; S1=[3,7,9,9,9,15,13,4,5]; CAP=[1,1,1,3,8,8,64,1,1]
def safe(mu): return (mu%2==1 and mu%8!=7) or mu%4==2 or mu%32 in (4,12,20) or mu%16==8 or mu==32
def cls(rid,mu):
    if rid==0: return safe(mu)
    if rid==1: return safe((5*mu)%64)
    if rid==2: return (mu%4 in (0,1)) and safe(mu)
    if rid==3: return mu%4==0 and safe(mu)
    if rid in (4,5): return mu%8==7
    if rid==6: return mu%4==0 and safe((5*mu)%64)
    if rid==7: return safe((2*mu)%64)
    if rid==8: return safe(mu)
CLS=np.array([[cls(r,mu) for mu in range(64)] for r in range(9)])
def WL(q,tau,j,dd,rid): return 4096*S3[rid]*8**dd+4*(tau+1+16*j)**3 <= 3*4096*16*(200+q)
def WU(q,tau,j,dd,rid): return 3*4096*16*(201+q)+1 <= 3*4096*CAP[rid]*8**dd+4*(tau+16*j)**3+4096*S3[rid]*8**dd
a_all=np.arange(1024); rows=sorted(set((a_all*a_all)%256)); W={r:int(((a_all*a_all)%256==r).sum()) for r in rows}
rep={r:int(np.nonzero((a_all*a_all)%256==r)[0][0]) for r in rows}
bvec=np.arange(1024)
def covered(wits,a):
    cov=np.zeros(1024,bool)
    for (rid,dd,j) in wits:
        c=(bvec+683*S1[rid]*2**dd+1023*683*j*(12*a*a+1023))%1024
        ok=(c%(2**dd)==0)
        ok&=CLS[rid][(c//2**dd)%64]
        cov|=ok
    return cov
def box_witnesses(q,tau):
    return [(rid,dd,j) for dd in range(5) for rid in range(9) for j in range(64) if WL(q,tau,j,dd,rid) and WU(q,tau,j,dd,rid)]
if __name__=='__main__':
    qs=range(int(sys.argv[1]),int(sys.argv[2])) if len(sys.argv)>2 else range(1400)
    tot=0; per={}; cache={}
    for q in qs:
        s=0
        for tau in range(16):
            wits=tuple(box_witnesses(q,tau))
            if wits not in cache:
                cache[wits]=sum(W[r]*int(covered(wits,rep[r]).sum()) for r in rows)
            s+=cache[wits]
        per[q]=s; tot+=s
    den=len(qs)*16*1024*1024
    from fractions import Fraction as F
    print(f'strips {qs.start}..{qs.stop-1}: covered {tot}/{den} = {F(tot,den)} ~ {tot/den:.6f}; distinct witness sets {len(cache)}')
    w=sorted(per.items(),key=lambda x:x[1])[:5]
    print('weakest strips (q, fraction):',[(q,round(v/(16*1024*1024),4)) for q,v in w])
    pickle.dump(per,open(f'per_{qs.start}_{qs.stop}.pkl','wb'))
