import random, sys
from fractions import Fraction as Fr
from fastroots import sqrt2adic
from menu import Q
from check3 import cands as full3
from cert2 import with_depth
from validate3 import point
import geo3
from tree3 import status
a=62; H=2**a; K=a+5+24; rng=random.Random(int(sys.argv[1]))
def even_from_odd(wp,K):
    R=sqrt2adic((4-3*wp*wp)%2**(K+3),K+3)
    for r in (R,-R):
        x=(-wp+r)
        if x%2==0 and (x//2)%2==0: return (x//2)%2**K
found=0
for it in range(3*10**6):
    lp=1+5184*rng.randrange(int(H*0.110)//5184,int(H*0.117)//5184)
    w0=even_from_odd(lp+H*15,a+8); lam0=w0%H; f0=lam0/H
    if lam0%81!=2: continue
    tlo=936+(1+f0)**3/6; thi=min(937.0,512+(13+f0)**3/6)
    if not tlo<thi: continue
    for _ in range(6000):
        wp=lp+H*(15+32*(4+8*rng.randrange(2**(K-a-8))))
        w0=even_from_odd(wp,K)
        if (w0>>a)%32==29 and ((w0>>(a+5))%8)==6 and ((-w0-wp)%2**K>>a)%32==19: break
    else: continue
    t=tlo+(thi-tlo)*rng.random()
    base=Q(wp)%(2**(K-2)); n0=int(Fr(t)*H**3); n=n0-((n0-base)%(2**(K-2)))
    while n%27!=6: n+=2**(K-2)
    G,S,ws=point(n,a)
    okm=any(status(c,S,G['g'],G['cs'])[0]=='ok' for c in geo3.avail3(G))
    c3=full3(n,H)
    c1=with_depth(n,H,1,lemmas=('A','B','L122a','L112','F236'))
    print('depth1',c1,'n',n,'tau',float(Fr(n,H**3)),'f0',float(G['f'][0][0]),'f+',float(G['f'][1][0]),'model ok',okm,'| depth-0 3-smooth menu:',sorted(set((x['j'],x['F'],x['rules'][0]) for x in c3))[:5],flush=True)
    if not c3:
        for d in (1,2):
            print('    depth',d,'ok?',with_depth(n,H,d,lemmas=('A','B','L122a','L112','F236')),flush=True)
    found+=1
    if found>=int(sys.argv[2]): break
print('found',found)
