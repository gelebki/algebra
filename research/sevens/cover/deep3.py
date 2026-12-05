"""For the realized exact-failure points, test deeper centres h = 3^f H / 2^j (j = 3..6) exactly."""
from fractions import Fraction as Fr
from menu import Q
from validate3 import point, exact
import geo3, tree3
a=59; H=2**a; K=a+35
pts=[]
for line in open('c/hits_a.txt'):
    hi,lo=map(int,line.split()); w0=((hi<<64)|lo)+H*57
    for t in (Fr(9363920,10000),Fr(9363990,10000),Fr(9364040,10000)):
        M=2**(K-2)*27; base=Q(w0)%2**(K-2)
        r=(base+2**(K-2)*((1-base)*pow(2**(K-2),-1,27)%27))%M
        n0=int(t*H**3); pts.append(n0-((n0-r)%M))
for depth in range(2,7):
    geo3.ALLOWED[0]=list(tree3.CENTRES)+[(-j,f) for j in range(2,depth+1) for f in range(6)]
    nf=0; ex_first=[]
    for n in pts:
        G,S,ws=point(n,a)
        ex=[c for c in geo3.avail3(G) if exact(n,a,c,ws)]
        if not ex: nf+=1
    print('centres up to 3^f H/2^%d:'%depth,'exact failures',nf,'of',len(pts),flush=True)
    if nf==0: break
geo3.ALLOWED[0]=list(tree3.CENTRES)+[(-j,f) for j in range(2,4) for f in range(6)]
for n in pts:
    G,S,ws=point(n,a)
    base=[c for c in geo3.avail3(G) if c[0]>=-2 and exact(n,a,c,ws)]
    if base: continue
    ex=[c for c in geo3.avail3(G) if exact(n,a,c,ws)]
    print('n',n,'n%27',n%27,'lam',[(w%H)%81 for w in ws],'covers',[(c[0],c[1],c[2],c[3],c[4],c[5][0], float(Fr(2**(a+c[0])*3**c[1],H))) for c in ex])
