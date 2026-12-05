import sys, signal, random
import tree2, geo2
from geo2 import *
from fastroots import roots_from_s
from menu import Q
from p2 import cands as fullcands
from validate2 import point
cells=list(roots_cells(Fr(sys.argv[4]),Fr(sys.argv[5])))
G=cells[int(sys.argv[1])]
def handler(s,f): raise KeyboardInterrupt
signal.signal(signal.SIGALRM,handler); signal.alarm(int(sys.argv[2]))
try: gsolve(G)
except KeyboardInterrupt: pass
print('gfails',len(GFAILS),flush=True)
a=30; H=2**a; K=a+5+24; rng=random.Random(5)
def sample_in(B,want):
    (a0,b0),(ap,bp)=B['f']; out=[]; tries=0
    while len(out)<want and tries<200000:
        tries+=1
        lam0=int((a0+(b0-a0)*Fr(rng.random()))*H)//8*8    # omega0 mod H, 8 | omega0
        s_lo=lam0//2+(B['I'][0]%2)*(H//2)
        _,wp,wm=roots_from_s(s_lo,a+2)
        fp=Fr(wp%H,H)
        if not (ap<=fp<=bp): continue
        # now choose high bits so that integer parts match
        for _ in range(4000):
            s=s_lo+(H//2)*(B['I'][0]//2*0)  # placeholder
            hi=rng.randrange(2**(K-a-5))*32+B['I'][0]
            w0=(lam0+H*hi)%2**K
            s=w0//2
            _,wp2,wm2=roots_from_s(s,K)
            if (wp2>>a)%32==B['I'][1] and ((wm2>>a)%32)==B['I'][2]:
                lo=int(B['T'][0]*H**3); hi3=int(B['T'][1]*H**3)
                base=Q(w0)%(2**(K-1))
                if (hi3-lo)//2**(K-1)<3: break
                n=base+((lo-base)//2**(K-1)+1+rng.randrange((hi3-lo)//2**(K-1)-1))*2**(K-1)
                Gp,S,ws=point(n,a)
                if Gp['g']==B['g'] and S['cs']==B['cs']:
                    out.append(n)
                break
    return out,tries
fails=0; tot=0
for B in GFAILS[::max(1,len(GFAILS)//int(sys.argv[3]))][:int(sys.argv[3])]:
    ns,tries=sample_in(B,3)
    for n in ns:
        tot+=1
        if not fullcands(n,a,first=True): fails+=1; print('GENUINE FAIL n=',n,float(Fr(n,H**3)),flush=True)
print('boxes sampled; n tested',tot,'full-menu fails',fails)
