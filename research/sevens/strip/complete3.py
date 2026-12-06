from check2 import RULES, try_rule
import random, math
g=2**38; G=3*g; rng=random.Random(9)
def acc(r):
    for a in range(-4,4):
        for c in (0,1):
            H=(g if c==0 else G)
            H=H*2**a if a>=0 else H//2**(-a)
            for name in RULES:
                if try_rule(r,H,name)=='ok': return True
    return False
rho=1.0; out=[]
while rho<8:
    N=300; f=0
    for _ in range(N):
        s=rng.randrange(int(rho*G*G),int(rho*1.01*G*G))
        if not acc(s*G): f+=1
    out.append((rho,f/N)); rho*=1.01
cur=None
for rho,f in out:
    if f==0:
        if cur is None: cur=[rho,rho]
        cur[1]=rho*1.01
    else:
        if cur: print('complete [%.4f, %.4f]'%tuple(cur)); cur=None
if cur: print('complete [%.4f, %.4f]'%tuple(cur))
print('fraction complete:', sum(math.log(1.01) for r,f in out if f==0)/math.log(8))
print('mean failure:', sum(f for r,f in out)/len(out))
