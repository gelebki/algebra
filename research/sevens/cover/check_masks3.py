"""Cross-check masks3 (mod 81, extended menu incl. 9H and half centres) against tree3.status on full states."""
import random, sys
from fractions import Fraction as Fr
import geo3
from validate3 import point
from tree3 import status
from masks3 import three_mask
from masks2 import two_adic
import tree3
geo3.ALLOWED[0]=list(tree3.CENTRES)+tree3.DEPTH2
def state81(S,i,rho,nn,aa,cs):
    Hm=pow(2,aa,81)
    if i==0: r=((rho,4),(0,4))
    elif i==1: r=((0,4),(rho,4))
    else: r=((0,4),((cs*Hm-rho)%81,4))
    return dict(S,rho=r,nn=(nn,3),aa=(aa,3))
rng=random.Random(int(sys.argv[1])); tot=0; bad=0; half=0; ev=0
for _ in range(int(sys.argv[2])):
    a=rng.randrange(28,40); H=2**a
    n=rng.randrange(935*H**3,937*H**3); n-=n%4
    G,S,ws=point(n,a)
    A=geo3.avail3(G)
    for t in range(40):
        n0=rng.randrange(0,5); n1=rng.randrange(0,5); L=rng.randrange(2,9)
        S2=dict(S,Z=((S['Z'][0][0]%2**n0,n0),(S['Z'][1][0]%2**n1,n1)),ell=(n%2**L,L))
        c=rng.choice(A); i=c[3]
        nn=rng.randrange(27); aa=rng.randrange(54); rho=rng.randrange(81)
        full=status(c,state81(S2,i,rho,nn,aa,G['cs']),G['g'],G['cs'])[0]=='ok'
        fast=((three_mask(c,nn,aa,81)>>rho)&1)==1 and two_adic(c,S2,G['g'])[0]=='ok'
        tot+=1; half+=(c[0]<0); ev+=(i==0)
        if full!=fast: bad+=1; print('MISMATCH',c[:5],c[5][0],full,fast)
print('mod-81 checks',tot,'half-centre',half,'even-root',ev,'mismatches',bad)
