import random, sys
from fractions import Fraction as Fr
from menu import Q, roots2
from validate2 import point, exact
from tree2 import status, avail
import geo2
from p2 import cands as fullcands
a=30; H=2**a; K=a+5+20+2
def make(I0,rng):
    # choose omega0 with integer part I0 at level 32, 8 | omega0
    lam=rng.randrange(0,H//8)*8
    Z0=rng.randrange(0,2**20)
    w0=lam+H*(I0+32*Z0)
    base=Q(w0)%(2**K)
    lo=935*H**3; hi=937*H**3
    n=base+((lo-base)//2**K+1+rng.randrange(0,(hi-lo)//2**K-1))*2**K
    return n
rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
I_target=tuple(map(int,sys.argv[1].split(',')))
found=0; tries=0; restricted_fail=0; full_fail=0
while found<int(sys.argv[3] if len(sys.argv)>3 else 40) and tries<200000:
    tries+=1
    n=make(I_target[0],rng)
    G,S,ws=point(n,a)
    I=[int(x[0]) for x in G['X']]+[None]
    I[2]=32*G['g']-S['cs']-I[0]-I[1]
    if tuple(I)!=I_target: continue
    found+=1
    av,_=avail(G)
    ok_r=any(status(c,S,G['g'])[0]=='ok' for c in av)
    if not ok_r:
        restricted_fail+=1
        full=fullcands(n,a,first=True)
        if not full: full_fail+=1
        print('n',n,'tau',float(Fr(n,H**3)),'f',[float(x[0]-int(x[0])) for x in G['X']],'restricted FAIL; full menu:',full[:1])
print('tries',tries,'found',found,'restricted fails',restricted_fail,'full fails',full_fail)
# second test: restricted to whole-cell candidate list
cells=list(geo2.roots_cells(Fr(935),Fr(937)))
cell=[G for G in cells if G['I']==I_target][0]
av7=geo2.avail2(cell)
rng=random.Random(7); found=0; tries=0; rf=0; stats={}
while found<200 and tries<400000:
    tries+=1
    n=make(I_target[0],rng)
    G,S,ws=point(n,a)
    I=[int(x[0]) for x in G['X']]; I.append(32*G['g']-S['cs']-I[0]-I[1])
    if tuple(I)!=I_target or G['g']!=cell['g'] or S['cs']!=cell['cs']: continue
    found+=1
    if not any(status(c,S,G['g'])[0]=='ok' for c in av7): rf+=1
print('cell-candidates only: found',found,'fail',rf)
