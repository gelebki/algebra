import random, sys
from fractions import Fraction as Fr
from fastroots import sqrt2adic
from menu import Q
from check3 import cands as full3
from validate3 import point
import geo3
from tree3 import status
from p2 import cands as p2c
a=int(sys.argv[1]); H=2**a; K=a+5+24; rng=random.Random(int(sys.argv[2]))
assert a%6==2
def even_from_odd(wp,K):
    R=sqrt2adic((4-3*wp*wp)%2**(K+3),K+3)
    for r in (R,-R):
        x=(-wp+r)
        if x%2==0:
            x//=2
            if x%2==0: return x%2**K
    raise Exception
def e3(t): return (6*(t-512))**(1/3)-13
def e6(t): return (6*(t-936))**(1/3)-1
found=0; out=[]
for it in range(10**6):
    u=rng.randrange(0,(H//32768)//576)
    lp=1+576*u
    wp_lo=lp+H*(15+32*(4+8*rng.randrange(2**18)))
    w0=even_from_odd(wp_lo,a+8)
    lam0=w0%H; f0=lam0/H
    if lam0%9!=2: continue
    tlo=936+(1+f0)**3/6; thi=512+(13+f0)**3/6
    if not (tlo<thi): continue
    # inner: choose high digits of omega+ to fix I0=29, Z0 = 6 mod 8, I-=19
    for _ in range(4000):
        wp=lp+H*(15+32*(4+8*rng.randrange(2**(K-a-8))))
        w0=even_from_odd(wp,K)
        if (w0>>a)%32==29 and ((w0>>(a+5))%8)==6:
            wm=(-w0-wp)%2**K
            if (wm>>a)%32==19: break
    else: continue
    t=tlo+(thi-tlo)*rng.random()
    base=Q(wp)%(2**(K-2))
    n0=int(Fr(t)*H**3)
    n=n0-((n0-base)%(2**(K-2)))
    while n%3: n+=2**(K-2)
    G,S,ws=point(n,a)
    print('n',n,'tau',float(Fr(n,H**3)),'I',G['I'],'g',G['g'],'cs',G['cs'],'S',S['Z'][0][0]%8,S['Z'][1][0]%8,S['ell'][0]%64,S['nn'][0]%3,S['rho'][0][0]%9,S['rho'][1][0]%9,flush=True)
    av=geo3.avail3(G)
    okf=any(status(c,S,G['g'],G['cs'])[0]=='ok' for c in av)
    c3=full3(n,H)
    print('   f<=1 model ok:',okf,'| exact 2-power menu:',bool(p2c(n,a,first=True)),'| exact depth-0 3-smooth menu:',sorted(set((x['j'],x['F'],x['rules'][0]) for x in c3))[:6],flush=True)
    found+=1
    if found>=int(sys.argv[3]): break
