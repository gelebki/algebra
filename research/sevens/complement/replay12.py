import json, sys, pilot
from pilot import tet, mval, find_t
for i in (40,52):
    ex=json.load(open(f'obst_{i}.json'))
    g=2**i; D=g//4; rec=0; surv=[]
    hyp_left=[]
    for n,_ in ex:
        n=int(n); t=find_t(n,D,i-2); hit=False; hyp=False
        for j in range(64):
            k=2*(t+j*D); r=n-tet(k)
            if r<=0: break
            for dd in range(5):
                H=D<<dd; m=mval(r,H,(4,4,5))
                if m is None or m>64*H*H: continue
                if m%12==1 and m>1: hit=True
                if m%4==1 and m>2189: hyp=True
        rec+=hit
        if not hyp: hyp_left.append(n)
    print(f'i={i}: failures {len(ex)}, recovered by 445 m=1 mod 12: {rec}; surviving even all-odd-445 hypothesis: {len(hyp_left)}')
    json.dump([str(n) for n in hyp_left],open(f'stubborn_{i}.json','w'))
