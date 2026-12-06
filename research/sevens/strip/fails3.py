from check3 import *
import random,sys
i=24;D=2**i; rng=random.Random(5); fl=[]
lo,hi=float(sys.argv[1]),float(sys.argv[2]); N=int(sys.argv[3])
for _ in range(N):
    n=rng.randrange(int(lo*D**3),int(hi*D**3))
    if check(n,i) is None: fl.append(n)
print(len(fl),'of',N)
for n in fl[:10]: print(n, n%8, n%9, n%5, n%7)
