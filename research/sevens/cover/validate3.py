import random, sys
from fractions import Fraction as Fr
from tree3 import status
import geo3
from menu import Q, roots2
from rules import accepts
from fastroots import roots_from_s
def point(n,a,nz=20,L=14):
    H=2**a; K=a+5+nz+2
    R=roots2(n%(2**K),K)
    ws=[[x for x in R if x%2==0][0], [x for x in R if x%4==1][0], [x for x in R if x%4==3][0]]
    ws=[w%(2**K) for w in ws]
    X=[Fr(w%(32*H),H) for w in ws]
    g=int(sum(X)/32); I=[int(x) for x in X]; cs=32*g-sum(I)
    f=[x-int(x) for x in X]
    G=dict(T=(Fr(n,H**3),)*2,f=((f[0],f[0]),(f[1],f[1])),g=g,cs=cs,I=tuple(I))
    S=dict(Z=(((ws[0]>>(a+5))%2**nz,nz),((ws[1]>>(a+5))%2**nz,nz)),ell=(n%2**L,L),
           nn=(n%27,3),aa=(a%54,3),rho=(((ws[0]%H)%81,4),((ws[1]%H)%81,4)))
    return G,S,ws
def exact(n,a,c,ws):
    e,f,F,i,k,rule,I,beta=c; H=2**a; h=2**(a+e)*3**f; d=1 if i==0 else 0
    w=ws[i]%(2**(a+e+d))+k*2**(a+e+d)
    C=sum(2*Q(x*h) for x in F); M=n-C-Q(w)
    if M<0 or M%h: return False
    return rule[0] in accepts(F,M//h,h)
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); a=int(sys.argv[2]); H=2**a; bad=0; none=0; tot=0; okc=0
    for _ in range(int(sys.argv[3])):
        n=rng.randrange(935*H**3,937*H**3); n-=n%4
        G,S,ws=point(n,a)
        av=geo3.avail3(G); found=False
        for c in av:
            st=status(c,S,G['g'],G['cs']); tot+=1
            if st[0]=='ok':
                okc+=1; found=True
                if not exact(n,a,c,ws): bad+=1; print('MISMATCH',n,c[:5],c[5][0])
            if st[0]=='need': print('unexpected need at point state',st,c[:5])
        if not found: none+=1
    print('a',a,'cands',tot,'ok',okc,'mismatch',bad,'no-ok',none)
