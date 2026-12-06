# n = nu * H^3 (H = 2^h), u = t*H. Slots at selector scale H/2^e: x = ({2^e t} + j)/2^e (in units of H),
# rho = nu - (4/3) x^3 (units H^3); window at rule scale G = H/2^f, f >= e: rho*8^f in [12,13].
import numpy as np, math
def covered(nu,t,E=12):
    for e in range(E):
        te=(t*2**e)%1.0
        for j in range(0,40):
            x=(te+j)/2**e
            rho=nu-(4/3)*x**3
            if rho<=0: break
            # need f>=e with 12<=rho*8^f<=13
            f=math.ceil(math.log(12/rho,8)) if rho<12 else 0
            for ff in (f-1,f,f+1):
                if ff>=e and 12<=rho*8**ff<=13: return True
    return False
for nu in [1.5,1.55,1.6,2,3,4,6,8,12,12.5,13,20,40,100,200]:
    ts=np.linspace(0,1,4001,endpoint=False)
    unc=sum(1 for t in ts if not covered(nu,t))
    print(nu,'uncovered t fraction',unc/len(ts))
