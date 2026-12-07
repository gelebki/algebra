"""Direct exact test of the union of all size-valid odd-scale shots (d in 3,5,7,9; i in 2..5; proved rows) on random
targets of the remaining subcell (M122 == 1 mod 3) at k = 36 (k == 0 mod 18) and k = 37, 38.  Diagnostic, not a row."""
import random, sys
from fractions import Fraction as Fr
sys.path.insert(0,'..')
from rows import Q3
Q=lambda x:(x**3-x)//6
def crit(row,M,g):
    if row=="(1,1,1)": return M<=g*g and Q3(M)
    if row=="(1,1,2)": return M<=g*g and Q3(2*M)
    if row=="(1,2,2)": return M<=g*g and Q3(M)
    if row=="(1,2,2)ext": return 2*M<=3*g*g and M%4==2 and M%3!=1           # bounded_rep122 + Legendre
    if row=="(1,1,4)": return M<=g*g and Q3(M) and M%8!=3
    if row=="(1,4,4)": return M<=g*g and Q3(M) and M%4 in (0,1)
AB={"(1,1,1)":(3,3),"(1,1,2)":(10,4),"(1,2,2)":(17,5),"(1,2,2)ext":(17,5),"(1,1,4)":(66,6),"(1,4,4)":(129,9)}
MENU=[]
exec(open('sizes_d.py').read().replace('print(','(lambda *a,**k:None)(').replace("tot.append((name,s))","tot.append((name,s)); MENU.append((d,i,name,s))"))
random.seed(7)
for k in (36,37,38):
    h=2**k; unc=0; tot=0; first=None; hist={}
    while tot<300:
        r0=h//64+2*random.randint(-2000,2000)
        base=Fr(17,16)*h*h-Fr(Q(r0),h); R0=round(base)+random.randint(-10**8,10**8); R0+=(6-R0)%8
        n=Q(r0)+h*R0; H=h//2
        if ((n-Q(r0+h))//H-(17*H*H-5)//3)%3!=1: continue
        tot+=1; ok=None
        for (d,i,row,s) in MENU:
            g=d*2**(k-i); A,B=AB[row]; r=r0+2**(k-i+1)*s; X=n-(g**3*A-g*B)//3-Q(r)
            if X<0 or X%g: continue
            if crit(row,X//g,g): ok=(d,i,row,s); break
        if ok: hist[ok[:2]]=hist.get(ok[:2],0)+1
        else:
            unc+=1
            if first is None: first=(n,r0,R0%8)
    print(f"k={k} (k mod 3 = {k%3}): {tot} subcell targets, uncovered by the whole odd-scale menu: {unc}; covering scales (d,i): {hist}")
    if first: print(f"   first uncovered: n = {first[0]}, r0 = {first[1]}")
