import sys, signal, random
import tree2, geo2
from geo2 import *
from validate2 import point
from p2 import cands as fullcands
from menu import Q
cells=list(roots_cells(Fr(935),Fr(937)))
G=cells[int(sys.argv[1])]
def handler(s,f): raise KeyboardInterrupt
signal.signal(signal.SIGALRM,handler); signal.alarm(int(sys.argv[2]))
try: gsolve(G)
except KeyboardInterrupt: pass
print('gfails',len(GFAILS))
B=GFAILS[len(GFAILS)//2]; print('box',B)
a=30; H=2**a; K=a+5+20+2; rng=random.Random(3)
# sample omega0 with f0 in box, then n; accept if (f+, I, g, cs) match box
(a0,b0),(ap,bp)=B['f']; found=0; tries=0; fails=0
while found<int(sys.argv[3]) and tries<3*10**6:
    tries+=1
    lam=(int((a0+(b0-a0)*Fr(rng.random()))*H)//8)*8
    w0=lam+H*(B['I'][0]+32*rng.randrange(2**20))
    base=Q(w0)%(2**K); lo=int(B['T'][0]*H**3); hi=int(B['T'][1]*H**3)
    if (hi-lo)//2**K<3: continue
    n=base+((lo-base)//2**K+1+rng.randrange((hi-lo)//2**K-1))*2**K
    Gp,S,ws=point(n,a)
    X=Gp['X']; I=[int(X[0][0]),int(X[1][0])]; fp=X[1][0]-I[1]
    if I[0]!=B['I'][0] or I[1]!=B['I'][1] or Gp['g']!=B['g'] or S['cs']!=B['cs'] or not (ap<=fp<=bp): continue
    found+=1
    if not fullcands(n,a,first=True): fails+=1; print('GENUINE FAIL n=',n)
print('tries',tries,'found',found,'full-menu fails',fails)
