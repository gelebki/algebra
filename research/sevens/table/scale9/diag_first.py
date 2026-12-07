"""Failure mode of every menu shot for the first uncovered k = 36 target found by menu_direct.py."""
import sys
sys.path.insert(0,'..')
exec(open('menu_direct.py').read().split("random.seed(7)")[0])
k=36; h=2**k; n=344800963262081499153756086359158; r0=1073739004; H=h//2
print("subcell M122 mod 3:",((n-Q(r0+h))//H-(17*H*H-5)//3)%3, "; lift check:", (n-Q(r0))%h==0)
from collections import Counter
modes=Counter()
for (d,i,row,s) in MENU:
    g=d*2**(k-i); A,B=AB[row]; r=r0+2**(k-i+1)*s; X=n-(g**3*A-g*B)//3-Q(r)
    if X%g: mode=f"congruence (X mod {d} part != 0)"
    else:
        M=X//g
        mode="box" if (M<0 or (row!='(1,2,2)ext' and M>g*g) or (row=='(1,2,2)ext' and 2*M>3*g*g)) else "norm"
        if mode=="norm": mode+=f" (M mod 8 = {M%8}, M mod 3 = {M%3})"
    modes[(d,i,mode)]+=1
for k_,v in sorted(modes.items()): print("  ",k_,v)
