"""Exact odd-singleton-lift checker on ACTUAL targets of the REPORT22 subclass
   k == 1 mod 18, r0 == 88 mod 1728, R0 == 150 mod 288, n = Q(r0) + h R0, h = 2^k, inside the frozen hole
   |n/h^3 - 17/16| <= 1/409600, |r0/(2h) - 1/128| <= 1/1440000.
Shots: sign s in {+1,-1}, scale g = h/2^i (i = 0..imax), row from the existing menu (rows.py, s<=3) plus (3,4,4),
lift r = (r_s mod g) + g m, m = 0,1,2,...  For each shot: M = (n - C - Q(r))/g, C = sum over pairs 2Q(a g).
Conditions in order: [index] r >= 0; [size] 0 <= M <= m_row^3 g^2 (box automatic); [norm] row criterion on M.
(Integrality is automatic: r_s is a root of Q(r) == n mod g.)"""
import sys, random
from fractions import Fraction as Fr
from rows import rows
Q=lambda x:(x**3-x)//6
def crit344(M):
    if M<=0 or M%4 in (1,2): return False
    while M%9==0: M//=9
    return M%9!=6
MENU=[(r['t'],r['P'],r['m']) for r in rows(3)]+[((3,4,4),crit344,3)]
def odd_roots(n,k):
    out={}
    for s in (1,-1):
        P=lambda v:(8*v**3+s*6*v*v+v)//3
        v=0
        for b in range(k-2):
            if (P(v)-n//4)%(1<<(b+1)): v+=1<<b
        r=(4*v+s)%(1<<k); assert (Q(r)-n)%(1<<k)==0 and r%4==s%4
        out[s]=r
    return out
def shots(n,k,imax=6):
    """yield (s,i,row,m,r,M,ok,fail) for every shot; stops lifting when M < 0"""
    h=1<<k; rt=odd_roots(n,k)
    for s in (1,-1):
        for i in range(imax+1):
            g=h>>i; base=rt[s]%g
            for (t,P,mm) in MENU:
                C=sum(2*Q(a*g) for a in t)
                for m in range(0,200):
                    r=base+g*m; X=n-C-Q(r); assert X%g==0
                    M=X//g
                    if M<0: break
                    if M>mm**3*g*g: yield (s,i,t,m,r,M,False,'size'); continue
                    yield (s,i,t,m,r,M,P(M),None if P(M) else 'norm')
def covered(n,k,imax=6):
    for sh in shots(n,k,imax):
        if sh[6]: return sh
    return None
if __name__=="__main__":
    random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
    k=int(sys.argv[1]); h=1<<k; nR=int(sys.argv[3]) if len(sys.argv)>3 else 20
    lo=Fr(1,64)-Fr(2,1440000); hi=Fr(1,64)+Fr(2,1440000)
    r0s=[r for r in range(int(lo*h)//1728*1728+88, int(hi*h)+1, 1728) if lo<=Fr(r,h)<=hi]
    tot=0; unc=[]; from collections import Counter; used=Counter()
    for r0 in r0s:
        Rlo=(Fr(17,16)-Fr(1,409600))*h*h-Fr(Q(r0),h); Rhi=(Fr(17,16)+Fr(1,409600))*h*h-Fr(Q(r0),h)
        a=int(Rlo)+1; a+=(150-a)%288; b=int(Rhi); cnt=(b-a)//288+1
        for _ in range(nR):
            R0=a+288*random.randrange(cnt); n=Q(r0)+h*R0
            assert n%4==0 and abs(Fr(n,h**3)-Fr(17,16))<=Fr(1,409600)
            sh=covered(n,k); tot+=1
            if sh: used[(sh[0],sh[1],sh[2])]+=1
            else: unc.append((r0,R0,n))
    print(f"k={k}: r0 values in subclass {len(r0s)}, targets checked {tot}, uncovered {len(unc)}")
    print("first working shot (sign, i, row):",used.most_common(12))
    for (r0,R0,n) in unc[:3]: print("UNCOVERED:",k,r0,R0,n)
