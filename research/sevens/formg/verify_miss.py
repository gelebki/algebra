import sys
from rules2 import load_raw, witnesses, Q
raw=load_raw(); n=int(sys.argv[1]); I=40; MOD=33426748355; RES=30185141352
print('n =',n,' n mod 4 =',n%4,' on progression:',n%MOD==RES,' n/g^3 =',round(n/2**(3*I),4))
for d in range(-12,6):
    Hs=sorted({mu*2**(I+d) for mu in range(1,33)})
    hit=None
    for H in Hs:
        w=witnesses(n,H,raw,'exact')
        if w: hit=(H,w[0]); break
    print(f'  d={d:3d}: ', 'none' if hit is None else f'H={hit[0]//2**(I+d)}*2^{I+d} k={hit[1][0]} {hit[1][1]}',flush=True)
