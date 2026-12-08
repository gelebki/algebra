"""Full-band rerun of the REPORT17 coverage checker (cover2.py model: nu = n/h^3 in [1,8), t = r0/(2h) in [0,1),
residues (R0, r0) mod 2^N) with ODD singleton lifts added (same row menu; (3,4,4) not used here, so the odd side is
purely 2-adic).  Per (nu,t) cell:
  1. even shots (cover2.py, exact) remove residue pairs;
  2. for each surviving r0 class with 8 | r0 (i.e. 4 | n), every refinement r0 mod 2^(E+3) gives the odd-root classes
     (a_+, a_-) mod 2^(E+1); the odd side certifies the class if for every tau_+ in [0,1) (dyadic recursion, depth D)
     and every (mu_+, mu_-) some odd shot of either sign is size-valid and in a good class (tau_- = Ep - 2t - tau_+,
     Vieta, Lean `odd_roots_vieta`; E = floor(2t + tau_+) + 1 in {1,2,3}, every E compatible with the cell kept).
  r0 classes with 8 !| r0 (4 !| n) cannot be helped by odd lifts.
Sizes: exact rational interval bounds (delta = 1/1000 absorbs the O(1/g^2) terms, h >= 2^14).
Usage: fullband.py N E maxI maxdepth D  -> holes (nu,t cell, residue pairs) + uncovered measure."""
import sys, pickle, time
if __name__!="__main__": sys.argv=[sys.argv[0],"5","5","2","0","0"]
from fractions import Fraction as Fr
from rows import rows, good_classes
N=int(sys.argv[1]); E=int(sys.argv[2]); maxI=int(sys.argv[3]); maxdepth=int(sys.argv[4]); D=int(sys.argv[5])
K=Fr(1); MOD=2**N; inv3N=pow(3,-1,MOD); delta=Fr(1,1000)
MODE=2**E; inv3=pow(3,-1,MODE); FULL=(1<<MODE)-1
Q=lambda x:(x**3-x)//6
ROWS=rows(3)
for idx,r in enumerate(ROWS): r['G']=good_classes(r['P'],N); r['GE']=good_classes(r['P'],E); r['T']=(-inv3N*r['B'])%MOD; r['id']=idx
ALL=frozenset(R0*MOD+a for R0 in range(MOD) for a in range(0,MOD,2))
# ---------------- even side (cover2.py) ----------------
EC={}
def okset(i,j,q,r):
    key=(i,(q-j)%MOD,r['id'])
    if key in EC: return EC[key]
    S=set()
    for R0 in range(MOD):
        for a in range(0,MOD,2):
            R=(2**i*R0+inv3N*(q-j)*(3*a*a-1))%MOD
            if ((R-r['T'])%MOD) in r['G']: S.add(R0*MOD+a)
    EC[key]=frozenset(S); return EC[key]
def even_shots(nu1,nu2,t1,t2,tlev):
    out=[]
    for i in range(0,min(maxI,tlev)+1):
        q=int(t1*2**i); tau1=t1*2**i-q; tau2=t2*2**i-q
        for j in range(0,200):
            u1=tau1+j; u2=tau2+j
            if Fr(4,3)*u1**3 > 8**i*nu2: break
            for r in ROWS:
                if not r['G']: continue
                gmin=8**i*nu1-Fr(4,3)*u2**3-Fr(r['A'],3); gmax=8**i*nu2-Fr(4,3)*u1**3-Fr(r['A'],3)
                if gmin>=0 and gmax<=r['m']**3-delta: out.append((i,j,q,r))
    return out
# ---------------- odd side ----------------
def roots(nmod,bits):
    out={}
    for s in (1,-1):
        v=0
        for b in range(bits-2):
            if ((8*v**3+s*6*v*v+v)//3-nmod//4)%(1<<(b+1)): v+=1<<b
        out[s]=(4*v+s)%(1<<bits)
    return out
OC={}
def odd_valid(nu1,nu2,x1,x2):
    """size-valid odd shots for tau in [x1,x2] (no dyadic crossing at levels <= maxI), nu in [nu1,nu2]"""
    key=(nu1,nu2,x1,x2)
    if key in OC: return OC[key]
    out=[]
    for i in range(maxI+1):
        q=int(x1*2**i); f1=x1*2**i-q; f2=x2*2**i-q
        for m in range(0,200):
            r1=f1+m; r2=f2+m
            if r1**3/6>8**i*nu2: break
            for ri,row in enumerate(ROWS):
                if not row['GE']: continue
                gmin=8**i*nu1-Fr(row['A'],3)-r2**3/6; gmax=8**i*nu2-Fr(row['A'],3)-r1**3/6
                if gmin>=0 and gmax<=row['m']**3-delta: out.append((i,ri,m-q))
    OC[key]=out; return out
MC={}
def gm(i,ri,c):
    key=(i,ri,c)
    if key not in MC: MC[key]=sum(1<<mu for mu in range(MODE) if (2**i*mu+c)%MODE in ROWS[ri]['GE'])
    return MC[key]
def unc_mask(nu1,nu2,x1,x2,a):
    """mu values not covered by any odd shot of the sign with root class a, on tau in [x1,x2]"""
    w=((3*a*a-1)//2)%MODE; unc=FULL
    L=2**maxI; pts=sorted(set([x1,x2]+[Fr(j,L) for j in range(L+1) if x1<Fr(j,L)<x2]))
    tot=0
    for (y1,y2) in zip(pts,pts[1:]):
        u=FULL
        for (i,ri,mp) in odd_valid(nu1,nu2,y1,y2):
            u&=~gm(i,ri,(-inv3*mp*w+inv3*ROWS[ri]['B'])%MODE)
            if not u: break
        tot|=u
    return tot
def minus_intervals(t1,t2,x1,x2):
    """All tau_- values reachable from t in [t1,t2], tau_+ in [x1,x2]:  r_- = E h - r0 - r_+ with
    E = floor(2t + tau_+) + 1 in {1,2,3} (r0 in [0,2h), r_+- in [0,h)).  Each E contributes the part of
    [E-2t2-x2, E-2t1-x1] inside [0,1].  (REPORT23 tried only E = 1, 2: cells with 2t + tau_+ > 2 were skipped.)"""
    out=[]
    for Ep in (1,2,3):
        lo=max(Ep-2*t2-x2,Fr(0)); hi=min(Ep-2*t1-x1,Fr(1))
        if lo<hi: out.append((lo,hi))
    return out
ODC={}
def odd_certifies(nu1,nu2,t1,t2,ap,am):
    key=(nu1,nu2,t1,t2,ap,am)
    if key in ODC: return ODC[key]
    def rec(x1,x2,d):
        if not unc_mask(nu1,nu2,x1,x2,ap): return True
        # tau_- range over t in [t1,t2] and tau_+ in [x1,x2], E in {1,2,3}
        ok=True
        for (lo,hi) in minus_intervals(t1,t2,x1,x2):
            if unc_mask(nu1,nu2,lo,hi,am): ok=False; break
        if ok: return True
        if d>=D: return False
        mid=(x1+x2)/2; return rec(x1,mid,d+1) and rec(mid,x2,d+1)
    L=2**maxI
    res=all(rec(Fr(c,L),Fr(c+1,L),0) for c in range(L))
    ODC[key]=res; return res
RC={}
def root_pairs(r0c):
    if r0c not in RC:
        B=E+3; S=set()
        for ext in range(0,2**B,MOD) if B>N else [0]:
            r=(r0c+ext)%2**max(B,N); rt=roots(Q(r)%2**(B+3) if False else Q(r)%(2**B),B)
            S.add((rt[1]%2**(E+1),rt[-1]%2**(E+1)))
        RC[r0c]=S
    return RC[r0c]
holes=[]; stats=dict(cells=0,odd_saved=0)
def solve(nu1,nu2,t1,t2,tlev,todo,depth):
    stats['cells']+=1
    rest=set(todo)
    for sh in even_shots(nu1,nu2,t1,t2,tlev):
        if not rest: break
        rest-=okset(*sh)
    if rest:
        r0s=set(x%MOD for x in rest)
        for r0c in r0s:
            if r0c%8: continue
            if all(odd_certifies(nu1,nu2,t1,t2,ap,am) for (ap,am) in root_pairs(r0c)):
                before=len(rest); rest={x for x in rest if x%MOD!=r0c}; stats['odd_saved']+=before-len(rest)
    if not rest: return
    if depth>=maxdepth: holes.append((nu1,nu2,t1,t2,tlev,frozenset(rest))); return
    if depth%2==0:
        mid=(nu1+nu2)/2; solve(nu1,mid,t1,t2,tlev,rest,depth+1); solve(mid,nu2,t1,t2,tlev,rest,depth+1)
    else:
        mid=(t1+t2)/2; solve(nu1,nu2,t1,mid,tlev+1,rest,depth+1); solve(nu1,nu2,mid,t2,tlev+1,rest,depth+1)
if __name__!='__main__': raise SystemExit
T0=time.time(); P=56
for p in range(P):
    nu1=K+7*K*p/P; nu2=K+7*K*(p+1)/P
    for s in range(2**maxI):
        solve(nu1,nu2,Fr(s,2**maxI),Fr(s+1,2**maxI),maxI,ALL,0)
    if p%8==7: print(f"  nu up to {float(nu2):.3f}: cells {stats['cells']}, holes {len(holes)}, {time.time()-T0:.0f}s",flush=True)
area=sum((h[1]-h[0])*(h[3]-h[2])*len(h[5]) for h in holes)/(7*K*len(ALL))
not4=sum((h[1]-h[0])*(h[3]-h[2])*sum(1 for x in h[5] if (x%MOD)%8) for h in holes)/(7*K*len(ALL))
print(f"N={N} E={E} maxI={maxI} depth={maxdepth} D={D}: cells {stats['cells']}, hole cells {len(holes)}, uncovered measure {float(area):.3e} (of which 4!|n: {float(not4):.3e}), odd-saved pairs {stats['odd_saved']}")
for hc in sorted(holes,key=lambda h:-(h[1]-h[0])*(h[3]-h[2])*len(h[5]))[:12]:
    print(f"  nu [{float(hc[0]):.5f},{float(hc[1]):.5f}] t [{float(hc[2]):.5f},{float(hc[3]):.5f}] : {len(hc[5])} pairs, 4|n pairs {sum(1 for x in hc[5] if (x%MOD)%8==0)}")
pickle.dump(dict(holes=holes,N=N,E=E),open(f"fullband_N{N}_E{E}_I{maxI}_d{maxdepth}_D{D}.pkl","wb"))
