"""Joint tree: discrete splits first (2-adic before 3-adic); geometry split only when all candidates are dead."""
import sys, time, random, statistics
from fractions import Fraction as Fr
from collections import Counter
import tree3
from tree3 import status, dsplit, root_state
from geo3 import avail3, roots_cells
AVC={}
def av(G):
    import geo3
    key=(G['T'],G['f'],G['g'],G['cs'],G['I'],None if geo3.ALLOWED[0] is None else tuple(geo3.ALLOWED[0]),None if geo3.ALLOWED_RULES[0] is None else tuple(geo3.ALLOWED_RULES[0]))
    if key not in AVC: AVC[key]=avail3(G)
    return AVC[key]
MIN=Fr(1,2**12)
def is3(v): return v in ('nn','aa') or (isinstance(v,tuple) and v[0]=='rho')
def choose(G,S):
    """returns ('ok',c) | ('d',var) | ('g',None)"""
    A=av(G)
    if A is None: return ('empty',None)
    needs2=Counter(); needs3=Counter()
    for c in A:
        st=status(c,S,G['g'],G['cs'])
        if st[0]=='ok': return ('ok',c)
        if st[0]=='need':
            v=st[1]
            if isinstance(v,tuple) and v[0]=='Z' and v[1]==2: v=('Z',0 if S['Z'][0][1]<=S['Z'][1][1] else 1)
            (needs3 if is3(v) else needs2)[v]+=1
    if needs2: return ('d',needs2.most_common(1)[0][0])
    if needs3: return ('d',needs3.most_common(1)[0][0])
    return ('g',None)
def gsplit(G):
    wT=(G['T'][1]-G['T'][0])/16; (a0,b0),(ap,bp)=G['f']; w0=b0-a0; w1=bp-ap
    if max(wT,w0,w1)<MIN: return None
    if wT>=max(w0,w1):
        a,b=G['T']; c=(a+b)/2; return [dict(G,T=(a,c)),dict(G,T=(c,b))]
    i=0 if w0>=w1 else 1
    a,b=G['f'][i]; c=(a+b)/2
    f1=list(G['f']); f1[i]=(a,c); f2=list(G['f']); f2[i]=(c,b)
    return [dict(G,f=tuple(f1)),dict(G,f=tuple(f2))]
STAT={'nodes':0,'leaves':0,'fail':0}
FAILS=[]
def solve(G,S,depth=0):
    STAT['nodes']+=1
    kind,x=choose(G,S)
    if kind=='empty': return ('empty',)
    if kind=='ok': STAT['leaves']+=1; return ('leaf',x)
    if kind=='d': return ('d',x,[solve(G,K,depth+1) for K in dsplit(S,x)])
    kids=gsplit(G)
    if kids is None or depth>90: STAT['fail']+=1; FAILS.append((G,S)); return ('fail',G,S)
    return ('g',[solve(K,S,depth+1) for K in kids])
def probe(G,S,rng):
    size=1; prod=1
    while True:
        kind,x=choose(G,S)
        if kind in ('empty','ok'): return size,kind
        if kind=='d': kids=[(G,K) for K in dsplit(S,x)]
        else:
            ks=gsplit(G)
            if ks is None: return size,'FAIL'
            kids=[(K,S) for K in ks]
        prod*=len(kids); size+=prod
        G,S=rng.choice(kids)
if __name__=='__main__':
    T1,T2=Fr(sys.argv[1]),Fr(sys.argv[2]); mode=sys.argv[3]
    cells=list(roots_cells(T1,T2))
    if mode=='knuth':
        rng=random.Random(1); tot=0; fails=0; N=int(sys.argv[4]); per=[]
        for _ in range(N):
            G=rng.choice(cells); s,k=probe(G,root_state(),rng); per.append(s)
            if k=='FAIL': fails+=1
        print('mean size per cell',f'{statistics.mean(per):.3g}','median',statistics.median(per),'max',max(per),'-> est total',f'{statistics.mean(per)*len(cells):.3g}','probe fails',fails)
    else:
        t0=time.time()
        lo,hi=int(sys.argv[4]),int(sys.argv[5])
        for idx in range(lo,min(hi,len(cells))):
            r=solve(cells[idx],root_state())
            if idx%50==0: print(idx,STAT,round(time.time()-t0),flush=True)
        print('DONE',STAT,round(time.time()-t0))
        for G,S in FAILS[:5]: print('FAIL',G,S)
