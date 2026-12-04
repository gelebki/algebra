import random, sys
from menu import *
a=int(sys.argv[1]); g=int(sys.argv[2]); N=int(sys.argv[3]); seed=int(sys.argv[4]) if len(sys.argv)>4 else 1
random.seed(seed); H=2**a; J=2**(g+1)
fails=[]
for _ in range(N):
    t=8**g*(8**random.random())
    n=int(t*H**3)+random.randrange(H**2)
    if not candidates(n,H,J): fails.append(n)
print(f"a={a} g={g} J={J}: {len(fails)}/{N} fail");
for n in fails[:3]: print("  fail n =",n,"t =",n/H**3)
