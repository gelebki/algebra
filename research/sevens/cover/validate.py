import random
from fractions import Fraction as Fr
from tree import *
from menu import Q, roots2
from rules import accepts
def state_of(n,a,nbits=20,L=14,fw=Fr(1,2**20)):
    H=2**a; K=a+nbits+2
    R=roots2(n%(2**K),K)
    w0=[x for x in R if x%2==0][0]%(2**K)
    wp=[x for x in R if x%4==1][0]%(2**K)
    wm=[x for x in R if x%4==3][0]%(2**K)
    assert (w0+wp+wm)%(2**(K-2))==0
    f0=Fr(w0%H,H); fp=Fr(wp%H,H); cs=(w0%H+wp%H+wm%H)//H
    O=((w0>>a)%(2**nbits),nbits),((wp>>a)%(2**nbits),nbits)
    t=Fr(n,H**3)
    B=Box(T=(t,t),f0=(f0,f0),fp=(fp,fp),cs=cs,O=O,ell=n%(2**L),L=L,a6=a%6,n3=n%3,
          rho=((w0%H)%9,(wp%H)%9))
    return B,(w0,wp,wm)
def exact(n,a,e,F,i,k,rule):
    H=2**a; h=2**(a+e); d=1 if i==0 else 0
    B,ws=state_of(n,a)
    w=ws[i]%(2**(a+e+d))+k*2**(a+e+d)
    C=sum(2*Q(c*h) for c in F); M=n-C-Q(w)
    if M<0 or M%h: return None
    m=M//h
    return rule[0] in accepts(F,m,h), m
random.seed(9)
if False:
  pass
random.seed(9); a=30; H=2**a; bad=0; okc=0; tot=0
for _ in range(300):
    n=random.randrange(930*H**3,942*H**3); n-=n%4
    B,_=state_of(n,a)
    for c in cands(B):
        st,_=evaluate(B,*c); tot+=1
        if st=='ok':
            okc+=1; r=exact(n,a,*c)
            if not r or not r[0]: bad+=1; print('MISMATCH',n,c[:4],c[4][0],r)
print('candidates',tot,'ok-verdicts',okc,'mismatches',bad)
random.seed(10); miss=0
for _ in range(300):
    n=random.randrange(930*H**3,942*H**3); n-=n%4
    B,_=state_of(n,a)
    if not any(evaluate(B,*c)[0]=='ok' for c in cands(B)): miss+=1; print('model finds nothing for',n)
print('point states without ok:',miss)
