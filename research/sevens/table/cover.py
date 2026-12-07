"""Finite coverage certificate for seven tetrahedral numbers via templates (a,b,c), dyadic scales and lifts.
Exact rational/integer arithmetic only.  See REPORT17 §2 for the derivation of every formula used here.
Target n <-> (r0, R0): r0 even in [0,2h), n = Q(r0) + h R0, nu = n/h^3 in [K, 8K), t = r0/(2h) in [0,1).
Shot (i, j, row): scale h_i = h/2^i, lift r = (r0 mod 2h_i) + 2 h_i j, u = frac(2^i t) + j,
   G = 8^i nu - (4/3) u^3 - A/3 must lie in [0, m^3 - delta]   (delta absorbs the exact O(1/h^2) terms),
   M mod 2^N = 2^i R0 + 3^{-1}(floor(2^i t) - j)(3 r0^2 - 1) - T,  T = -3^{-1} B  (mod 2^N),  M mod 2^N in good(row).
Usage: python3 cover.py K N maxI maxdepth [lean]"""
import sys
from fractions import Fraction as Fr
from rows import rows, good_classes
K=Fr(sys.argv[1]); N=int(sys.argv[2]); maxI=int(sys.argv[3]); maxdepth=int(sys.argv[4]); lean=len(sys.argv)>5
MOD=2**N; inv3=pow(3,-1,MOD); delta=Fr(1,1000)
ROWS=rows(3,lean)
for r in ROWS: r['G']=good_classes(r['P'],N); r['T']=(-inv3*r['B'])%MOD
ROWS=[r for r in ROWS if r['G']]
RES=[(R0,a) for R0 in range(MOD) for a in range(0,MOD,2)]      # R0 mod 2^N, r0 mod 2^N (r0 even)
def shots(nu1,nu2,t1,t2,tlev):
    """geometrically valid shots for the cell [nu1,nu2] x [t1,t2] (t-cell dyadic of level tlev)"""
    out=[]
    for i in range(0,min(maxI,tlev)+1):
        q=int(t1*2**i)             # floor(2^i t) constant on the cell since tlev >= i
        tau1=t1*2**i-q; tau2=t2*2**i-q
        for j in range(0,64):
            u1=tau1+j; u2=tau2+j
            if Fr(4,3)*u1**3 > 8**i*nu2: break
            for r in ROWS:
                gmin=8**i*nu1-Fr(4,3)*u2**3-Fr(r['A'],3); gmax=8**i*nu2-Fr(4,3)*u1**3-Fr(r['A'],3)
                if gmin>=0 and gmax<=r['m']**3-delta: out.append((i,j,q,r))
    return out
def res_ok(sh,R0,a):
    i,j,q,r=sh
    R=(2**i*R0 + inv3*(q-j)*(3*a*a-1))%MOD
    return ((R-r['T'])%MOD) in r['G']
holes=[]; ncells=0; maxi_used=0; maxj_used=0
def solve(nu1,nu2,t1,t2,tlev,todo,depth):
    global ncells,maxi_used,maxj_used
    S=shots(nu1,nu2,t1,t2,tlev); rest=[]
    for (R0,a) in todo:
        hit=None
        for sh in S:
            if res_ok(sh,R0,a): hit=sh; break
        if hit: maxi_used=max(maxi_used,hit[0]); maxj_used=max(maxj_used,hit[1])
        else: rest.append((R0,a))
    ncells+=1
    if not rest: return
    if depth>=maxdepth: holes.append((nu1,nu2,t1,t2,tlev,rest)); return
    # split the longer side (in a scale-aware sense): alternate nu and t
    if depth%2==0:
        mid=(nu1+nu2)/2; solve(nu1,mid,t1,t2,tlev,rest,depth+1); solve(mid,nu2,t1,t2,tlev,rest,depth+1)
    else:
        mid=(t1+t2)/2; solve(nu1,nu2,t1,mid,tlev+1,rest,depth+1); solve(nu1,nu2,mid,t2,tlev+1,rest,depth+1)
# initial partition: nu in [K,8K) into 56 equal parts, t into 2^maxI dyadic parts
P=56
for p in range(P):
    nu1=K+7*K*p/P; nu2=K+7*K*(p+1)/P
    for s in range(2**maxI):
        solve(nu1,nu2,Fr(s,2**maxI),Fr(s+1,2**maxI),maxI,RES,0)
tot=len(RES)
print(f"K={K} N={N} maxI={maxI} depth={maxdepth} lean={lean}: cells examined {ncells}, hole cells {len(holes)}, max i used {maxi_used}, max j used {maxj_used}")
for hcell in holes[:12]:
    nu1,nu2,t1,t2,tl,rest=hcell
    print(f"  hole nu in [{float(nu1):.5f},{float(nu2):.5f}] t in [{float(t1):.4f},{float(t2):.4f}]: {len(rest)}/{tot} residue pairs, e.g. {rest[:4]}")
import pickle; pickle.dump(holes,open(f"holes_K{sys.argv[1].replace('/','_')}_N{N}_I{maxI}_d{maxdepth}{'_lean' if lean else ''}.pkl","wb"))
