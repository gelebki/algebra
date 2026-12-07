"""Finite coverage certificate (fast version of cover.py; identical mathematics, residue sets cached per shot).
Usage: python3 cover2.py K N maxI maxdepth [lean]"""
import sys, pickle
from fractions import Fraction as Fr
from rows import rows, good_classes
K=Fr(sys.argv[1]); N=int(sys.argv[2]); maxI=int(sys.argv[3]); maxdepth=int(sys.argv[4]); lean=len(sys.argv)>5 and sys.argv[5]=='lean'
MOD=2**N; inv3=pow(3,-1,MOD); delta=Fr(1,1000)
ROWS=[r for r in rows(3,lean)]
for idx,r in enumerate(ROWS): r['G']=good_classes(r['P'],N); r['T']=(-inv3*r['B'])%MOD; r['id']=idx
ROWS=[r for r in ROWS if r['G']]
ALL=frozenset(R0*MOD+a for R0 in range(MOD) for a in range(0,MOD,2))
cache={}
def okset(i,j,q,r):
    key=(i,j%(3*MOD),q%(3*MOD),r['id'])     # residue depends on (q-j) mod 2^N only; keep a safe key
    if key in cache: return cache[key]
    S=set()
    for R0 in range(MOD):
        for a in range(0,MOD,2):
            R=(2**i*R0+inv3*(q-j)*(3*a*a-1))%MOD
            if ((R-r['T'])%MOD) in r['G']: S.add(R0*MOD+a)
    cache[key]=frozenset(S); return cache[key]
def shots(nu1,nu2,t1,t2,tlev):
    out=[]
    for i in range(0,min(maxI,tlev)+1):
        q=int(t1*2**i); tau1=t1*2**i-q; tau2=t2*2**i-q
        for j in range(0,200):
            u1=tau1+j; u2=tau2+j
            if Fr(4,3)*u1**3 > 8**i*nu2: break
            for r in ROWS:
                gmin=8**i*nu1-Fr(4,3)*u2**3-Fr(r['A'],3); gmax=8**i*nu2-Fr(4,3)*u1**3-Fr(r['A'],3)
                if gmin>=0 and gmax<=r['m']**3-delta: out.append((i,j,q,r))
    return out
holes=[]; stats=dict(cells=0,maxi=0,maxj=0)
def solve(nu1,nu2,t1,t2,tlev,todo,depth):
    stats['cells']+=1
    S=shots(nu1,nu2,t1,t2,tlev); rest=set(todo)
    for sh in S:
        if not rest: break
        hit=rest & okset(*sh)
        if hit:
            rest-=hit; stats['maxi']=max(stats['maxi'],sh[0]); stats['maxj']=max(stats['maxj'],sh[1])
    if not rest: return
    if depth>=maxdepth: holes.append((nu1,nu2,t1,t2,tlev,frozenset(rest))); return
    if depth%2==0:
        mid=(nu1+nu2)/2; solve(nu1,mid,t1,t2,tlev,rest,depth+1); solve(mid,nu2,t1,t2,tlev,rest,depth+1)
    else:
        mid=(t1+t2)/2; solve(nu1,nu2,t1,mid,tlev+1,rest,depth+1); solve(nu1,nu2,mid,t2,tlev+1,rest,depth+1)
P=56
for p in range(P):
    nu1=K+7*K*p/P; nu2=K+7*K*(p+1)/P
    for s in range(2**maxI):
        solve(nu1,nu2,Fr(s,2**maxI),Fr(s+1,2**maxI),maxI,ALL,0)
area=sum((h[1]-h[0])*(h[3]-h[2])*len(h[5]) for h in holes)/(7*K*len(ALL))
print(f"K={K} N={N} maxI={maxI} depth={maxdepth} lean={lean}: cells {stats['cells']}, hole cells {len(holes)}, uncovered measure fraction {float(area):.3e}, max i {stats['maxi']}, max j {stats['maxj']}")
for hc in sorted(holes,key=lambda h:-len(h[5]))[:10]:
    print(f"  nu [{float(hc[0]):.5f},{float(hc[1]):.5f}] t [{float(hc[2]):.5f},{float(hc[3]):.5f}] : {len(hc[5])} residue pairs, e.g. {[ (x//MOD,x%MOD) for x in sorted(hc[5])[:5]]}")
pickle.dump(dict(K=K,N=N,holes=holes),open(f"holes_{str(K).replace('/','_')}_N{N}_I{maxI}_d{maxdepth}{'_lean' if lean else ''}.pkl","wb"))
