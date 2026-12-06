from check2 import *
import random
D=2**30; rng=random.Random(2)
res=[]
nu=1.0
while nu<1200:
    f=0;N=300
    for _ in range(N):
        n=rng.randrange(int(nu*D**3),int(nu*1.06*D**3))
        if check(n,D,A=range(-8,6),J=12)[0] is None: f+=1
    res.append((round(nu,2),f/N)); nu*=1.06
for x in res: print(x)
