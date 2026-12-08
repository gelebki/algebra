"""REPORT24 §4: does the 3-adic escape fraction keep falling with d = 243?  Random 3-adic subclasses of F
(R0, r0 refined mod 27*W_F, k mod 486, all inside F), menu d in {1,3,9,27,81,243}; each subclass decided exactly.
Usage: e3b.py seed count"""
import os, sys, random
os.environ['DSET']='1,3,9,27,81,243'
seed,cnt=int(sys.argv[1]),int(sys.argv[2])
sys.argv=[sys.argv[0],'12','8','0','1/100000','1/100000']
exec(open('neighborhood.py').read().split('if __name__=="__main__":')[0])
WF=27*4**12*16; assert W%(27*WF)==0
from collections import Counter
random.seed(seed); res=Counter(); fx=Counter(); R0b,r0b=R0s,r0s; with81=Counter()
for _ in range(cnt):
    a=random.randrange(27); b=random.randrange(27); kk=60+18*random.randrange(27)
    R0s=R0b+WF*a; r0s=r0b+WF*b
    S=analyse(kk)
    if S['ambiguous']: res['ambiguous']+=1; continue
    if S['alive']:
        res['repaired']+=1; fx[S['alive'][0][0]]+=1
        if all(x[0]==243 for x in S['alive']): res['repaired only by 243']+=1
    else: res['hole']+=1
print(dict(res), 'first repairing d:',dict(fx))
