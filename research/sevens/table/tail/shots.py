"""Shared exact machinery for REPORT24.
A shot = (d, i, row, s): scale g = d*2^(k-i), template row (a,b,c) (C = sum 2Q(a g)), singleton r = r0 + 2^(k-i+1) s
(r0 the even root of Q(r0) == n mod 2h in [0,2h)).  For n == 2 mod 4 every integral singleton has this form
(odd r would force 4 | n - C, and 2^(k-i) | C).  M = (n - C - Q(r))/g when integral.
Exact identity (sympy-checked, see verify.py):  L*M = N,  L = 3 d 4^i,
  N = 3*8^i R0 - d^3 A h^2 + d 4^i B - 3*4^i s r0^2 - 3*2^(i+1) r0 h s^2 - 4 h^2 s^3 + 4^i s.
Criteria (rows.py, Legendre [paper] + elementary reductions; (3,4,4): Dickson-Jones regularity, Doyle et al.
Table 1 row 89 [paper]):"""
from fractions import Fraction as Fr
from rows import rows, Q3
Q=lambda x:(x**3-x)//6
def crit344(M):
    if M<=0 or M%4 in (1,2): return False
    while M%9==0: M//=9
    return M%9!=6
def v2(x): return 99 if x==0 else (x&-x).bit_length()-1
# menu rows: the 20 scaled rows of rows.py (2^s (a,b,c), s<=3) + unscaled (3,4,4)
ROWS=[dict(t=r['t'],A=r['A'],B=r['B'],m=r['m'],P=r['P'],name=str(r['t'])) for r in rows(3)]
ROWS.append(dict(t=(3,4,4),A=155,B=11,m=3,P=crit344,name='(3, 4, 4)'))
def is122(t): return t[1]==t[2]==2*t[0]
def ext122(M,t):
    """REPORT18 bounded_rep122 (Lean, given three squares; Legendre [paper]): base (1,2,2) at g' = 2^s g, M' = M/2^s,
    represented in the template box if M' == 2 mod 4, M' !== 1 mod 3, 2M' <= 3 g'^2  (window 1.5 m^3 g^2)."""
    s=v2(t[0]) if t[0]>0 else 0
    if M%(1<<s): return False
    Mp=M>>s
    return Mp%4==2 and Mp%3!=1
def Nval(R0,r0,h,d,i,A,B,s):
    return 3*8**i*R0-d**3*A*h*h+d*4**i*B-3*4**i*s*r0*r0-3*2**(i+1)*r0*h*s*s-4*h*h*s**3+4**i*s
def shot(n,k,r0,R0,d,i,row,s):
    """exact evaluation: returns (r, integral, M or None)"""
    h=1<<k; g=d*(h>>i); r=r0+(1<<(k-i+1))*s
    C=sum(2*Q(a*g) for a in row['t'])
    X=n-C-Q(r)
    if X%g: return r,False,None
    M=X//g
    assert 3*d*4**i*M==Nval(R0,r0,h,d,i,row['A'],row['B'],s)
    return r,True,M
