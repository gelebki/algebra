import random, sys
sys.path.insert(0,'../complement')
from pilot import find_t
from sel3 import Q, ok122, exc
def blind(n,D,i):
    u=find_t(n,D,i)
    return all(((n-Q(2*(u+j*D)))//D)%3!=1 for j in range(3)), u
def eqfail(n,H,E):
    v=find_t(n,E,(E.bit_length()-1))
    for j in range(48):
        k=2*(v+j*E); q=Q(k)
        if k>=6*E*16 or q>n or (n-q)%H: continue
        m=(n-q)//H-H*H+1
        if 0<=m<=H*H and not exc(m): return False
    return True
rng=random.Random(7)
for i in (8,10,12,16,20):
    D=2**i; E=D//16; found=None; tries=0
    while found is None:
        tries+=1
        n=rng.randrange(189*D**3,207*D**3-5*D+1)
        if n%5 not in (2,3): continue
        b,u=blind(n,D,i)
        if not b: continue
        if eqfail(n,81*E,E) and eqfail(n,5*D,E):
            found=n
    print(f'i={i}: n = {found} (n/D^3 = {found/D**3:.3f}, n mod 5 = {found%5}); blind, 5D impossible (mod 5), 81D/16 fails; tries {tries}')
