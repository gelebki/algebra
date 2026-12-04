# Per-root safety in the joint model.
# Root of class j (omega_j = j mod 3) at position a in [0,1), lifts t>=0 (free-term position y=a+t).
# Option (F,t) available iff gamma_F + y^3/6 <= lam <= gamma_F + kappa_F + y^3/6  (asymptotic window).
# 3-adic local data: U mod 3^(e+1), c' = (3 omega^2-1)/2 mod 3^(e+1)  -> K = (U-t)c'/3 + E_F/24 mod 3^e, valid iff eps_F = U-t (mod 3).
# 2-adic local data: n mod 2^A, rho mod 2^(A+1), r=3^b mod 2^(A+3) -> K = (n - C_F(r) - Q(rho+t r))/r mod 2^A.
# Root is SAFE iff for every (3-adic state, 2-adic state) some available option is certified at both primes.
import json, numpy as np
from fractions import Fraction as Fr
from common import *
class Model:
    def __init__(s, forms, e=4, A=5, E3=6, A2=7):
        s.F=forms; s.e=e; s.A=A
        P3=3**e; P2=2**A
        for x in forms:
            x['ft']=tuple(map(tuple,x['f'])); x['gF']=Fr(*x['g']); x['kF']=Fr(*x['kap'])
            c3=np.zeros(3**E3,bool); c3[x['c3']]=True
            x['g3']=c3.reshape(3**(E3-e),P3).all(axis=0)       # class mod 3^e certified iff all lifts certified
            c2=np.zeros(2**A2,bool); c2[x['c2']]=True
            x['g2']=c2.reshape(2**(A2-A),P2).all(axis=0)
        s.P3=P3; s.P2=P2
        M3=3**(e+1)
        # achievable c' classes mod 3^(e+1) for root classes 0 and 1/2 (W mod 3^(e+1))
        s.cls={}
        for j in (0,1):
            cs=set()
            for W in range(j,M3,3):
                cs.add(((3*W*W-1)*pow(2,-1,M3))%M3)
            s.cls[j]=sorted(cs)
        s.inv8=pow(8,-1,P3)
        # 2-adic: states (n mod P2, rho mod 2P2, r mod 8P2) with r ranging over powers of 3
        rs=sorted(set(pow(3,b,8*P2) for b in range(1,8*P2+1)))
        s.rs=rs
    def avail(s,lam,a,tmax=60):
        O=[]
        for fi,x in enumerate(s.F):
            if x['gF']>lam: continue
            for t in range(tmax):
                y=a+t; y3=y**3/6
                if x['gF']+y3>lam: break
                if lam<=x['gF']+x['kF']+y3: O.append((fi,t))
        return O
    def A3sets(s,O,j,q=None):
        """distinct sets (as bool arrays over O) of 3-adically certified+valid options, over all 3-adic states"""
        M3=3**(s.e+1); P3=s.P3
        U=np.arange(M3) if q is None else np.arange(q,M3,3)
        rows=[]
        for c in s.cls[0 if j==0 else 1]:
            cols=[]
            for fi,t in O:
                x=s.F[fi]
                num=(8*(U-t)*c+x['E'])%M3
                ok=(num%3==0)
                K=((num//3)*s.inv8)%P3
                cols.append(ok & x['g3'][K])
            rows.append(np.stack(cols,axis=1))
        return np.unique(np.concatenate(rows),axis=0)
    def A2sets(s,O):
        P2=s.P2; out=[]
        n=np.arange(P2)
        for r in s.rs:
            rinv=pow(r,-1,P2)
            Cs={fi:const(s.F[fi]['ft'],r)%P2 for fi in set(fi for fi,t in O)}
            for rho in range(2*P2):
                cols=[]
                for fi,t in O:
                    w=(rho+t*r)%(2*P2)
                    Qw=(((w**3-w)%(2*P2))//2*pow(3,-1,P2))%P2
                    K=((n-Cs[fi]-Qw)*rinv)%P2
                    cols.append(s.F[fi]['g2'][K])
                out.append(np.stack(cols,axis=1))
        return np.unique(np.concatenate(out),axis=0)
    def safe(s,lam,a,j,q=None,O=None):
        if O is None: O=s.avail(lam,a)
        if not O: return False,O,None
        S3=s.A3sets(O,j,q); S2=s.A2sets(O)
        # adversary wins iff some row of S3 AND some row of S2 is all-false
        inter=(S3.astype(np.uint8)@S2.T.astype(np.uint8))
        bad=np.argwhere(inter==0)
        return len(bad)==0,O,(S3,S2,bad)
if __name__=="__main__":
    import sys
    F=json.load(open('forms.json'))
    m=Model(F)
    for lam in [Fr(3,2),Fr(5),Fr(12),Fr(30),Fr(50),Fr(100),Fr(300),Fr(1000)]:
        for a in [Fr(1,10),Fr(1,2),Fr(9,10)]:
            for j in (0,1):
                ok,O,_=m.safe(lam,a,j)
                print(float(lam),float(a),j,len(O),ok)
