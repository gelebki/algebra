import json, sys, pilot
from pilot import tet, kmax_Q_le, roots3
def classify(n):
    """per b: window k-count; return ('empty' if all windows empty) else ('noroot')"""
    tot=0; nonempty=0
    b=1
    while True:
        M=3**b
        if M**3//8>=n: break
        lo_r=M**3//8+1; hi_r=(M**3-1)//4
        Qhi=n-lo_r; Qlo=n-hi_r
        if Qhi>=0:
            klo=kmax_Q_le(Qlo-1)+1 if Qlo>0 else 0
            khi=kmax_Q_le(Qhi)
            w=max(0,khi-klo+1)
            if w: nonempty+=1; tot+=3*w/(3*M)
        b+=1
    return nonempty,tot
for i,seed in ((40,70291),(52,70291)):
    rec=json.load(open(f'pilot_{i}_{seed}.json'))
    fails=[x for x in rec if not x['watson']]
    import collections
    c=collections.Counter()
    for x in fails:
        ne,e=classify(int(x['n']))
        c['all windows empty' if ne==0 else ('window < period (E<1), no root inside' )]+=1
    both=sum(1 for x in rec if not x['watson'] and not x['hits'])
    print(i,'watson failures',len(fails),dict(c),'persist under both constructions',both)
