from check2 import RULES, try_rule
import random
H=2**40; rng=random.Random(7)
def acc(r,amin=-3,amax=4):
    for a in range(amin,amax):
        G=H*2**a if a>=0 else H//2**(-a)
        for name in RULES:
            if try_rule(r,G,name)=='ok': return True
    return False
rho=1.0; out=[]
while rho<8:
    N=400; f=0
    for _ in range(N):
        s=rng.randrange(int(rho*H*H),int(rho*1.005*H*H))
        if not acc(s*H): f+=1
    out.append((rho,f/N)); rho*=1.005
# print complete cells merged
cur=None
for rho,f in out:
    if f==0:
        if cur is None: cur=[rho,rho]
        cur[1]=rho*1.005
    else:
        if cur: print('complete [%.4f, %.4f]'%tuple(cur)); cur=None
if cur: print('complete [%.4f, %.4f]'%tuple(cur))
import math
print('fraction of log-octave complete:', sum(math.log(1.005) for r,f in out if f==0)/math.log(8))
print('worst cells', sorted(out,key=lambda x:-x[1])[:5])
