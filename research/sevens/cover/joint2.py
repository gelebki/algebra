"""joint tree with one-step lookahead variable choice."""
import sys, random, statistics
from fractions import Fraction as Fr
from collections import Counter
import tree3
from tree3 import status, dsplit, root_state
from joint import av, gsplit, is3
def evalnode(G,S):
    A=av(G)
    if A is None: return 'empty',None,None
    needs=Counter()
    for c in A:
        st=status(c,S,G['g'],G['cs'])
        if st[0]=='ok': return 'ok',c,None
        if st[0]=='need':
            v=st[1]
            if isinstance(v,tuple) and v[0]=='Z' and v[1]==2: v=('Z',0 if S['Z'][0][1]<=S['Z'][1][1] else 1)
            needs[v]+=1
    return 'open',None,needs
def leafy(G,S):
    k,_,_=evalnode(G,S); return k in ('ok','empty')
def choose(G,S):
    k,c,needs=evalnode(G,S)
    if k!='open': return (k,c)
    if not needs: return ('g',None)
    best=None
    for v,cnt in needs.most_common(6):
        kids=dsplit(S,v)
        score=sum(1 for K in kids if leafy(G,K))/len(kids)
        key=(score,cnt/len(kids))
        if best is None or key>best[0]: best=(key,v)
    return ('d',best[1])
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
STAT={'nodes':0,'leaves':0,'fail':0}; FAILS=[]
def solve(G,S,depth=0):
    STAT['nodes']+=1
    kind,x=choose(G,S)
    if kind=='empty': return ('empty',)
    if kind=='ok': STAT['leaves']+=1; return ('leaf',x)
    if kind=='d': return ('d',x,[solve(G,K,depth+1) for K in dsplit(S,x)])
    kids=gsplit(G)
    if kids is None or depth>90: STAT['fail']+=1; FAILS.append((G,S)); return ('fail',G,S)
    return ('g',[solve(K,S,depth+1) for K in kids])
if __name__=='__main__':
    from geo3 import roots_cells
    tree3.SMAX=int(sys.argv[3]); import tree2; tree2.SMAX=tree3.SMAX
    cells=list(roots_cells(Fr(935),Fr(937)))
    for idx in map(int,sys.argv[2].split(',')):
        rng=random.Random(2); per=[]; kinds=Counter()
        for _ in range(int(sys.argv[1])):
            s,k=probe(cells[idx],root_state(),rng); per.append(s); kinds[k]+=1
        print(idx,cells[idx]['I'],'SMAX',tree3.SMAX,'est size',f'{statistics.mean(per):.3g}','median',statistics.median(per),'max',f'{max(per):.3g}',dict(kinds),flush=True)
