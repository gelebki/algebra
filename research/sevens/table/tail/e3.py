"""REPORT24 §4: 3-power scales.  Q is onto Z/3^j, so there is no structural bar; this computes exactly which 3-adic
subclasses of the certified family F (R0, r0 refined mod 9*W_F, k mod 162) are repaired by d in {27, 81}
(menu d in {1,3,9,27,81}, i <= 12, rows, standard box + REPORT18 ext, N = 8 bits).  Usage: e3.py shard nshards"""
import os, sys
os.environ['DSET']='1,3,9,27,81'
shard,nsh=int(sys.argv[1]),int(sys.argv[2])
sys.argv=[sys.argv[0],'12','8','0','1/100000','1/100000']
exec(open('neighborhood.py').read().split('if __name__=="__main__":')[0])
WF=27*4**12*16
assert W%(9*WF)==0
from collections import Counter
res=Counter(); fixers=Counter(); idx=0
R0base,r0base=R0s,r0s
for a in range(9):
    for b in range(9):
        for kk in range(60,60+162,18):
            idx+=1
            if idx%nsh!=shard: continue
            R0s=R0base+WF*a; r0s=r0base+WF*b
            S=analyse(kk)
            if S['ambiguous']: res['ambiguous']+=1
            elif S['alive']: res['repaired']+=1; fixers[tuple(S['alive'][0][:4])]+=1
            else: res['hole']+=1
print(dict(res)); print(fixers.most_common(6))
