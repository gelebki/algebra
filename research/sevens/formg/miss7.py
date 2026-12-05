"""Step 3: exhaustive replay for one n over physical scales H = mu*2^(I+d), mu <= MU, d in D (deduplicated),
every raw frame (rules2.load_raw, no class filtering), exact mode, exact integer windows."""
import sys
from rules2 import load_raw, witnesses, Q
raw=load_raw()
def run(n,I,ds,MU,mode='exact'):
    Hs=sorted({mu*2**(I+d) for mu in range(1,MU+1) for d in ds})
    hits=[]
    for H in Hs:
        w=witnesses(n,H,raw,mode,first=False)
        hits+= [(H,)+x for x in w]
    return Hs,hits
n=283360964966030604636901030857107625627; I=40
Hs,h=run(n,I,[-4,-3,-2,-1,0,1,2],32)
print('scales g/16..4g, mu<=32: distinct physical H',len(Hs),' (pairs (mu,d):',32*7,') witnesses',len(h))
Hs2,h2=run(n,I,[-5],32)
new=[x for x in h2 if x[0] not in set(Hs)]
print('adding g/32: new physical H',len(set(Hs2)-set(Hs)),' witnesses',len(new))
for x in new: print('   H=%d (=%s), k=%d, %s, m=%d'%(x[0], f"{x[0]//2**35}*2^35", x[1], x[2], x[3]))
