import random
from fractions import Fraction as Fr
from tree2 import *
from menu import Q, roots2
from rules import accepts
def point(n,a,nz=20,L=14):
    H=2**a; K=a+5+nz+2
    R=roots2(n%(2**K),K)
    ws=[[x for x in R if x%2==0][0], [x for x in R if x%4==1][0], [x for x in R if x%4==3][0]]
    ws=[w%(2**K) for w in ws]
    X=[Fr(w%(32*H),H) for w in ws]
    g=sum(X)/32; assert g.denominator==1; g=int(g)
    Z=[(w>>(a+5))%(2**nz) for w in ws]
    I=[int(x) for x in X]; cs=32*g-sum(I)
    G=dict(T=(Fr(n,H**3),)*2,X=((X[0],X[0]),(X[1],X[1])),g=g)
    S=dict(Z=((Z[0],nz),(Z[1],nz)),ell=(n%2**L,L),a6=a%6,n3=n%3,rho=((ws[0]%H)%9,(ws[1]%H)%9),cs=cs)
    return G,S,ws
def exact(n,a,c,ws):
    e,F,i,k,rule,I=c; h=2**(a+e); d=1 if i==0 else 0
    w=ws[i]%(2**(a+e+d))+k*2**(a+e+d)
    C=sum(2*Q(x*h) for x in F); M=n-C-Q(w)
    if M<0 or M%h: return False
    return rule[0] in accepts(F,M//h,h)
random.seed(21); a=30; H=2**a; bad=0; none=0; tot=0
for _ in range(400):
    n=random.randrange(935*H**3,937*H**3); n-=n%4
    G,S,ws=point(n,a)
    av,unc=avail(G)
    found=False
    for c in av:
        st=status(c,S,G['g']); tot+=1
        if st[0]=='ok':
            found=True
            if not exact(n,a,c,ws): bad+=1; print('MISMATCH',n,c[:4],c[4][0])
    if not found: none+=1
print('checked',tot,'mismatch',bad,'no-ok points',none)
