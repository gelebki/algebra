# Which (S mod m, T mod m) pairs occur for zero-sum 7-tuples? Enumerate residues of z mod m (exact local count):
# z mod M where M = 6m*?  We need S = sum z^2/2, T = sum z^3/6 mod m: these depend on z mod 12m (safe).
import itertools, math
def occ(m, r=10):
    seen=set()
    rng=range(-r,r+1)
    for t in itertools.product(rng, repeat=6):
        z7=-sum(t)
        if abs(z7)>r: continue
        zs=t+(z7,)
        S=sum(x*x for x in zs)//2; T=sum(x**3 for x in zs)//6
        seen.add((S%m,T%m))
    return seen
for m in (2,3,4,8,9):
    s=occ(m, r=5)
    allp={(a,b) for a in range(m) for b in range(m)}
    print('m',m,'missing (S mod m, T mod m):',sorted(allp-s))
