import json, collections, sys, pilot
from pilot import tet, mval, nonexc, find_t
EXC=set([1,17,29,33,89,93,101,137,221,233,353,377,689,1037,1109,1361,1409,1697,1793,2189])
i=int(sys.argv[1]); rec=json.load(open(f'pilot_{i}_70291.json'))
fails=[int(x['n']) for x in rec if not x['hits'] and not x['watson']]
g=2**i; D=g//4
hyp_close=0; prem=0; why=collections.Counter(); cex=None
for n in fails:
    t=find_t(n,D,i-2); close=False
    for j in range(64):
        k=2*(t+j*D); r=n-tet(k)
        if r<=0: break
        H=4*D
        m=mval(r,H,(4,4,5))
        if m is None or m>64*H*H or m%4!=1: continue
        if m not in EXC: close=True
        m5=mval(r,H,(4,5,5))
        if m5 is None or m5<0: why['455 window fails (m445<(61H^2-1)/3)']+=1; continue
        prem+=1
        assert m5%4==0
        c=[]
        if m%20==5: c.append('O5')
        if m%36==9: c.append('O9')
        if m5%5 not in (0,1,4): c.append('455:mod5')
        elif not nonexc(m5): c.append('455:exc')
        why[(m%5, m5%5, tuple(c))]+=1
        if cex is None: cex=(n,j,m,m5)
    hyp_close+=close
print(f'i={i}: failures {len(fails)}; closed if 4X^2+4Y^2+5Z^2 represented every m=1 mod 4 beyond 2189: {hyp_close}')
print('slots satisfying premise (m445=1 mod 4, 455 window holds):',prem)
for k,v in sorted(why.items(),key=lambda x:-x[1]): print(' ',k,v)
print('first counterexample (n, j, m445, m455):',cex)
