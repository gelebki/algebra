import random, sys, time
from menu import *
a=int(sys.argv[1]); g=int(sys.argv[2]); N=int(sys.argv[3]); cls=sys.argv[4]
H=2**a; random.seed(a*7+g); jl=smooth3(2**(g+1)); f=[]
for _ in range(N):
    t=8**g*(8**random.random()); n=int(t*H**3)+random.randrange(H**2)
    if cls=='0': n+=(-n)%4
    else: n+= (1-n)%4 if random.random()<1/3 else ((2-n)%4 if random.random()<0.5 else (3-n)%4)
    if not candidates_all(n,H,None,jlist=jl): f.append(n)
print(f"a={a} (n ~ 2^{3*a}) g={g} class {'n=0 mod 4' if cls=='0' else 'n!=0 mod 4'}: {len(f)}/{N} fail; first: {f[:1]}")
