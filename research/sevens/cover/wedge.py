import random, sys
from fractions import Fraction as Fr
from fastroots import roots_from_s
from menu import Q
from check3 import cands as full3      # 3-smooth j <= 16, depth 0, rules table
from validate3 import point, exact
import geo3
from tree3 import status
a=int(sys.argv[4]); H=2**a; K=a+5+24
T=(Fr(479621,512),Fr(239811,256))
e_lo=(6*(float(T[0])-512))**(1/3)-13; e_hi=(6*(float(T[1])-512))**(1/3)-13
rng=random.Random(int(sys.argv[1])); found=0; f_menu_fail=0; full_fail=0; tries=0
I0,Ip,Im=29,15,19
while found<int(sys.argv[2]) and tries<2*10**6:
    tries+=1
    f0=e_hi+rng.random()*float(sys.argv[3])     # beyond the line by < delta
    lam0=int(f0*H)//8*8
    s_lo=lam0//2+(I0%2)*(H//2)
    _,wp,_=roots_from_s(s_lo,a+2)
    if not (wp%H)/H<1/8192: continue
    for _ in range(64):
        hi=rng.randrange(2**(K-a-5))*32+I0; w0=(lam0+H*hi)%2**K
        _,wp2,wm2=roots_from_s(w0//2,K)
        if (wp2>>a)%32==Ip and (wm2>>a)%32==Im: break
    else: continue
    lo=int(T[0]*H**3); hi3=int(T[1]*H**3); base=Q(w0)%(2**(K-1))
    n=base+((lo-base)//2**(K-1)+1+rng.randrange((hi3-lo)//2**(K-1)-1))*2**(K-1)
    G,S,ws=point(n,a)
    if G['I']!=(I0,Ip,Im) or G['g']!=2 or G['cs']!=1: continue
    found+=1
    av=geo3.avail3(G)
    okf=any(status(c,S,G['g'],G['cs'])[0]=='ok' for c in av)
    if not okf:
        f_menu_fail+=1
        c=full3(n,H)
        if not c: full_fail+=1; print('FULL-MENU FAIL n=',n,flush=True)
        else: print('f<=1 menu fails; rescued by',sorted(set((x['j'],x['F'],x['rules'][0]) for x in c))[:4],'n=',n,flush=True)
print('found',found,'f<=1 fails',f_menu_fail,'full depth-0 fails',full_fail,'tries',tries)
