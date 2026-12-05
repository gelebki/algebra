from intervals import *
import sys
cases=[(38850811854848,4096),(2108907619588391199863082677176,2**30),(2137837048427698181359836785788,2**30)]
for n,H in cases:
    print(f"class of n={n} (t={n/H**3:.3f}), H=2^{H.bit_length()-1}")
    for d in range(4):
        dI,pI,log,L=cover_class(n,H,d)
        gd=gaps(dI,n,L,H); gp=gaps(pI,n,L,H)
        tot=lambda g: sum(c for _,_,c in g)
        cont=[g for g in gd if g[0]<=n/H**3<=g[1]]
        print(f"  depth {d}: definite gaps {len(gd)} intervals / {tot(gd)} points; possible-union gaps {len(gp)} / {tot(gp)}; target t in a definite gap: {bool(cont)}")
        if d==3 or gd: print("     largest definite gaps (t-range, #points):",sorted(gd,key=lambda g:-g[2])[:4])
    sys.stdout.flush()
