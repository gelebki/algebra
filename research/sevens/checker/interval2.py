import numpy as np, collections
from export import box_witnesses, covered, S1
q,tau=310,0
ws=box_witnesses(q,tau)
print('witnesses',ws)
stat=collections.Counter(); bymu=collections.Counter()
for a in range(1,1024,4):
    cov=covered(ws,a)
    for b in np.nonzero(~cov)[0]:
        mus=[]
        for (rid,dd,j) in ws:
            c=(b+683*S1[rid]*2**dd+1023*683*j*(12*a*a+1023))%1024
            if c%2**dd: continue
            mus.append((rid,dd,j,(c//2**dd)%64, 10-dd))   # mu known mod 2^(10-dd)
        zero=any(m[3]% (2**min(6,m[4]))==0 for m in mus)
        stat['has mu=0 (needs finer valuation)' if zero else 'no zero-mu witness']+=1
        for m in mus: bymu[(m[0],m[3])]+=1
print(stat)
print(bymu.most_common(15))
