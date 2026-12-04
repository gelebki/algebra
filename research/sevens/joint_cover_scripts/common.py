# Common exact helpers. Q(x)=(x^3-x)/6, T(x)=x(x+1)/2.
from fractions import Fraction as Fr
def Q(x): return (x**3-x)//6
def T(x): return x*(x+1)//2
def const(f,r):
    """C_F(r): f = tuple of ('T',k) / ('S',j)."""
    C=0
    for t,k in f:
        if t=='S': R=k*r; C+=(R**3-R)//3
        else: s=k*r; assert s%2==1; C+=(s**3-s)//24
    return C
def cap(f,r):
    """largest K such that every representation of K respects the variable bounds."""
    return min((k*(k*r)**2 if t=='S' else k*T((k*r-1)//2)) for t,k in f)
def eps(f): return (sum(k for t,k in f if t=='T')-sum(k for t,k in f if t=='S'))%3
def Eval(f): return sum(k for t,k in f if t=='T')+8*sum(k for t,k in f if t=='S')
def gamma(f): return sum((Fr(k**3,24) if t=='T' else Fr(k**3,3)) for t,k in f)
def kappa(f): return min((Fr(k**3,8) if t=='T' else Fr(k**3)) for t,k in f)
def roots3(n,M):
    """the three 3-adic roots of Q(w)=n, mod 3^M, as integers in [0,3^M); index j = class mod 3.
    Uses that t -> Q(3t+j) is a bijection of Z_3 (digit-by-digit)."""
    out=[]
    for j in range(3):
        t=0
        for e in range(1,M):
            m=3**e
            for d in range(3):
                tt=t+d*3**(e-1)
                if (Q(3*tt+j)-n)%m==0: t=tt;break
            else: raise Exception("no digit")
        w=3*t+j
        assert (Q(w)-n)%3**(M-1)==0
        out.append(w%3**M)
    return out
