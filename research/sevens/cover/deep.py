from intervals import *
from depth import D_ok, counts
from abctest import abc
H=2**30
for n in [4021491305994704981952348843532,2784041027784245409005998191256]:
    print(f"class of n={n}:")
    gap_n=None
    for d in range(7):
        dI,pI,log,L=cover_class(n,H,d); g=gaps(dI,n,L,H)
        print(f"  depth {d}: definite gaps {[(round(x,3),round(y,3)) for x,y,_ in g]}")
        if d==3 and g:
            x,y,c=g[0]; first=int(x*H**3)
            gap_n=first+((n-first)%L)        # an actual integer in the class inside the gap
        if not g:
            # which candidate of depth d covers the depth-(d-1) gap region?
            break
    if gap_n:
        print(f"  explicit failing integer for D at depth 3: N={gap_n}  (N mod 4={gap_n%4}, t={gap_n/H**3:.4f})")
        for d in range(7):
            rows=abc(gap_n,H>>d,16*2**d)
            c=counts(rows)
            good=[r for r in rows if D_ok(r)]
            print(f"    depth {d}: {c}" + (f"  certified by h/H={good[0]['h']/H}, F={good[0]['F']}, m/h^2={good[0]['r']:.4f}" if good else ""))
            if good: break
