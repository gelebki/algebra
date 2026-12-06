import sys,random
from mix import *
i=int(sys.argv[1]); N=int(sys.argv[2]); U=int(sys.argv[3]); D=2**i
rng=random.Random(11); fails=[]; surv=0
while surv<N:
    n=rng.randrange(189*D**3,207*D**3-5*D+1)
    if not survivor(n,D,i): continue
    surv+=1
    if not mixed(n,D,i,UMAX=12) and not mixed(n,D,i,J=10,BETA=range(1,20),UMAX=U): fails.append(n)
print(i,surv,'fails',len(fails),fails[:4])
