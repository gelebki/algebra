"""Soundness under partial information: truncate digits, every 'ok' must hold for the true n."""
import random, sys
from fractions import Fraction as Fr
from validate3 import point, exact
import geo3, tree3
geo3.ALLOWED[0]=list(tree3.CENTRES)+tree3.DEPTH2
from tree3 import status
rng=random.Random(int(sys.argv[1])); a=int(sys.argv[2]); H=2**a
bad=0; okc=0; tot=0
for _ in range(int(sys.argv[3])):
    n=rng.randrange(935*H**3,937*H**3); n-=n%4
    G,S,ws=point(n,a)
    av=geo3.avail3(G)
    for trial in range(4):
        n0=rng.randrange(0,5); n1=rng.randrange(0,5); L=rng.randrange(2,9)
        r0=rng.randrange(0,5); r1=rng.randrange(0,5); q=rng.randrange(0,4); kk=rng.randrange(-1,4)
        S2=dict(S,Z=((S['Z'][0][0]%2**n0,n0),(S['Z'][1][0]%2**n1,n1)),ell=(n%2**L,L),
                rho=((S['rho'][0][0]%3**r0,r0),(S['rho'][1][0]%3**r1,r1)),nn=(n%3**q,q),
                aa=((a%(2*3**kk),kk) if kk>=0 else (0,-1)))
        for c in av:
            st=status(c,S2,G['g'],G['cs']); tot+=1
            if st[0]=='ok':
                okc+=1
                if not exact(n,a,c,ws): bad+=1; print('UNSOUND',n,c[:5],c[5][0],'nz',n0,n1,'L',L)
print('partial-info checks',tot,'ok',okc,'unsound',bad)
