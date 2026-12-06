from forms import rep
import numpy as np
N=400000
for c in [(4,5,6),(1,5,6),(1,2,3),(4,4,5),(2,2,5),(1,2,2),(4,5,9)]:
    R=rep(c,N); miss=np.nonzero(~R)[0]
    odd=[int(x) for x in miss if x%2]
    # describe misses mod 64 for m> 1000 excluding those divisible by 16
    big=[int(x) for x in miss if x>2000]
    cls=sorted(set(x%64 for x in big if x%16))
    print(c,'largest odd miss',odd[-3:] if odd else None,'#odd',len(odd),' classes mod64 of large misses (not 0 mod16):',cls)
    # among m≡0 mod16 large, check if pattern m/4
    d16=[x for x in big if x%16==0]
    ok=all((not R[x//4]) for x in d16 if x//4>500)
    print('   misses 0 mod16 <=> m/4 miss:', ok, ' and m/4 miss implies m miss:', all((not R[4*y]) for y in range(600,N//4) if not R[y]))
