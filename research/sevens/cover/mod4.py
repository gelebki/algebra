import random, sys
from menu import *
a=int(sys.argv[1]); H=2**a; random.seed(3)
for g in [1,2,3,4]:
    J=2**(g+1); res={}
    for cls in range(4):
        f=0; N=300
        for _ in range(N):
            t=8**g*(8**random.random()); n=int(t*H**3); n+= (cls-n)%4
            if not candidates_all(n,H,J): f+=1
        res[cls]=f
    print(f"g={g} J={J} all branches: failures per n mod 4 (of 300):",res); sys.stdout.flush()
