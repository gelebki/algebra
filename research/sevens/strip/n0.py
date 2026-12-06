from sympy import divisors, factorint
from check2 import Q, NotExc
import math
n0=995602543121835306865925527701
k0=int(round((6*n0)**(1/3)))
while Q(k0)>n0: k0-=1
for k in range(k0, k0-3000, -1):
    r=n0-Q(k)
    # equal-centre (1,1,1) at any H | r with H^3-H <= r <= 2H^3-H, NotExc(r/H - H^2 + 1)
    lo=int((r/2)**(1/3))-2; hi=int(r**(1/3))+2
    f=factorint(r, limit=10**6)
    # only use small-factor divisors
    sm=1
    for p,e in f.items():
        if p<10**6: sm*=p**e
    for H in divisors(sm):
        if lo<=H<=hi and H**3-H<=r<=2*H**3-H:
            M=r//H-H*H+1
            if r%H==0 and NotExc(M):
                print('k',k,'H',H,'M',M); raise SystemExit
print('none')
