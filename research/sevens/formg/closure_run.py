"""Driver: regenerate the 40 sampled uncovered states of interval_diag.py (same seed and order) and run closure.py
stage 1 (geometry + precision) and, for states not closed, stage 2 (odd moduli 3, 5 and b = 1 scales, all frames)."""
import sys, random, numpy as np
from fractions import Fraction as F
import closure as C
_ARGS=sys.argv[1:]; ns={}; sys.argv=[sys.argv[0],"EXT144"]
exec(open('density2.py').read().split('num=0; boxes=0')[0],ns)
P0,P1,R,NS=F(255,2),F(128),1,40
rng=random.Random(5); boxes=[]; p=P0
while p<P1:
    th=F(0)
    while th<1:
        mask=ns['cover_mask'](ns['active'](p,p+F(1,4),th,th+F(1,16)))
        ts,ss=np.nonzero(~mask[R::4]); ts=ts*4+R
        boxes.append((p,th,ts,ss)); th+=F(1,16)
    p+=F(1,4)
states=[]
for _ in range(NS):
    p,th,ts,ss=boxes[rng.randrange(len(boxes))]
    k=rng.randrange(len(ts)); states.append(((p,p+F(1,4),th,th+F(1,16)),int(ts[k]),int(ss[k])))
    rng.randrange((1<<38)//16); rng.randrange(1000)    # same draws as interval_diag.py (Dg//16 at i=40, then S block)
E=int(_ARGS[0]) if len(_ARGS)>0 else 2; DEP=int(_ARGS[1]) if len(_ARGS)>1 else 3
summ={'closed':0,'partial':0,'open':0}
for idx,st in enumerate(states):
    c1,u1=C.closed(st,1,E,DEP)
    if u1==0: res=('closed','stage1'); 
    else:
        c2,u2=C.closed(st,2,E,DEP)
        res=('closed','stage2') if u2==0 else (('partial',f'{c2} children closed, {u2} open') if c2>0 else ('open',''))
    summ[res[0]]+=1
    print(idx, 'box p',float(st[0][0]),'theta',float(st[0][2]),'t',st[1],'S',st[2],'->',res,flush=True)
print('SUMMARY',summ)
