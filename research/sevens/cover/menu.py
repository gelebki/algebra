"""Exact checker for the coupled-centre construction (even dyadic branch).
n = Q(w) + sum_i [Q(c_i jH + x_i) + Q(c_i jH - x_i)],  m = (n - C - Q(w))/(jH),  C = 2 sum Q(c_i jH).
Sufficient: jH | n-C-Q(w), 0 <= m <= cmin^3 (jH)^2, m represented by the form (certified rule).
Forms (rules provable from Legendre): (1,1,1),(1,2,2): m != 4^e(8l+7);  (1,1,2): m != 4^e(16l+14)."""
from fractions import Fraction
from math import isqrt
def Q(w): return (w**3-w)//6
def icbrt(x):
    if x<=0: return 0
    r=1<<((x.bit_length()+2)//3)
    while True:
        y=(2*r+x//(r*r))//3
        if y>=r: break
        r=y
    while r**3>x: r-=1
    while (r+1)**3<=x: r+=1
    return r
FORMS={(1,1,1):'s3',(1,2,2):'s3',(1,1,2):'s112'}
def rep(F,m):
    if m<0: return False
    if m==0: return True
    k=m
    if FORMS[F]=='s3':
        while k%4==0: k//=4
        return k%8!=7
    else:  # x^2+y^2+2z^2: m != 4^e(16l+14)
        while k%4==0: k//=4
        return k%16!=14
def smooth3(J):
    out=[]; p2=1
    while p2<=J:
        p=p2
        while p<=J: out.append(p); p*=3
        p2*=2
    return sorted(out)
def even_root(n,H):   # unique even w0 in [0,2H) with Q(w0) = n mod H
    s=0; b=1
    while b<H:
        if (Q(2*s)-n)%(2*b)!=0: s+=b
        b*=2
    assert (Q(2*s)-n)%H==0
    return 2*s
def candidates(n,H,J,forms=FORMS,detail=False):
    w0=even_root(n,H); out=[]
    for j in smooth3(J):
        for F in forms:
            C=sum(2*Q(c*j*H) for c in F); cm=min(F)
            top=n-C                       # Q(w) <= top
            if top<0: continue
            lo=top-cm**3*(j*H)**3         # Q(w) >= lo
            # w range: Q(w) in [lo,top]; w = w0 + 2kH
            wmax=icbrt(6*top)+2
            wmin=max(0,icbrt(6*lo)-2) if lo>0 else 0
            k=max(0,(wmin-w0)//(2*H))
            while True:
                w=w0+2*k*H
                if w>wmax: break
                M=top-Q(w)
                if 0<=M<=cm**3*(j*H)**3:
                    ok_div = M%(j*H)==0
                    res=None
                    if ok_div:
                        m=M//(j*H); res=rep(F,m)
                        if res:
                            if not detail: return True
                    if detail: out.append((j,F,k,ok_div,res))
                k+=1
    return out if detail else False

def v2(j):
    e=0
    while j%2==0: j//=2; e+=1
    return e
def candidates_fast(n,H,J,forms=FORMS,detail=False,jlist=None):
    """Same test, but for multiplier j=2^e 3^f walk the comb w = r_e (mod 2^{e+1}H), r_e the even root of Q(w)=n mod 2^e H."""
    roots={}; out=[]
    for j in (jlist or smooth3(J)):
        e=v2(j)
        if e not in roots: roots[e]=even_root(n,H*2**e)
        r=roots[e]; step=2**(e+1)*H
        for F in forms:
            C=sum(2*Q(c*j*H) for c in F); cm=min(F); top=n-C
            if top<0: continue
            lo=top-cm**3*(j*H)**3
            wmin=icbrt(6*lo) if lo>0 else 0
            wmax=icbrt(6*top)+2
            k=max(0,(wmin-r)//step)
            while True:
                w=r+k*step
                if w>wmax: break
                M=top-Q(w)
                if 0<=M<=cm**3*(j*H)**3:
                    dv=(M%(j*H)==0); res=None
                    if dv:
                        res=rep(F,M//(j*H))
                        if res and not detail: return True
                    if detail: out.append((j,F,w,dv,res))
                k+=1
    return out if detail else False

def roots2(c,m):
    """all w mod 2^(m+1) with Q(w) = c mod 2^m"""
    S=[w for w in range(4) if (Q(w)-c)%2==0]; i=1
    while i<m:
        S=[w+d*2**(i+1) for w in S for d in (0,1) if (Q(w+d*2**(i+1))-c)%(2**(i+1))==0]
        i+=1
    return sorted(set(w%(2**(m+1)) for w in S))
def candidates_all(n,H,J,forms=FORMS,detail=False,jlist=None):
    """all root branches: w with Q(w) = n mod 2^e H (any parity)."""
    a=H.bit_length()-1; RT={}; out=[]
    for j in (jlist or smooth3(J)):
        e=v2(j)
        if e not in RT: RT[e]=roots2(n%(2**(a+e)),a+e)
        step=2**(a+e+1)
        for F in forms:
            C=sum(2*Q(c*j*H) for c in F); cm=min(F); top=n-C
            if top<0: continue
            lo=top-cm**3*(j*H)**3
            wmin=icbrt(6*lo) if lo>0 else 0; wmax=icbrt(6*top)+2
            for r in RT[e]:
                k=max(0,(wmin-r)//step)
                while True:
                    w=r+k*step
                    if w>wmax: break
                    M=top-Q(w)
                    if 0<=M<=cm**3*(j*H)**3 and M%(j*H)==0:
                        res=rep(F,M//(j*H))
                        if res and not detail: return True
                        if detail: out.append((j,F,w,res))
                    k+=1
    return out if detail else False
