"""Sufficient cover of the REPORT22 residual subclass by ODD singleton lifts (rows: the existing even-index menu of
rows.py, i.e. 2^s x {(1,1,1),(1,1,2),(1,2,2),(1,1,4),(1,4,4)}, s <= 3; (3,4,4) needs a 3-adic residue of the odd root,
which is not class data, so it is not used here).
Subclass: k == 1 mod 18 (k >= 40), r0 == 88 mod 1728, R0 == 150 mod 288, nu in [17/16 -+ 1/409600].
Class data: refine r0 mod 2^15*27; then n == Q(r0) mod 2^14 and the odd roots a_s == r_s mod 2^12 (s = +1, -1) are known.
Free parameters per sign s: tau_s = r_s/h in [0,1) (top-scale root), mu_s = R_h^(s) mod 2^E, R_h^(s) = (n - Q(r_s))/h.
Shot (s, i, row, m): g = h/2^i, lift r = r_s^(g) + g m (m >= 0), r_s^(g) = r_s mod g, rho = frac(2^i tau_s) + m,
   M/g^2 = 8^i nu - A/3 + B/(3g^2) - (rho^3 - rho/g^2)/6        (size: 0 <= M <= m_row^3 g^2, exact interval bounds)
   M == 2^i mu_s - 3^{-1} m'(3 a_s^2 - 1)/2 + 3^{-1} B  (mod 2^E),  m' = m - floor(2^i tau_s)  (derivation: REPORT23 §2).
A sign covers the class if for every tau-cell and every mu some shot is size-valid on the cell and its M class mod 2^E is
good for the row (criterion true on every member).  Usage: oddcover.py E maxI maxdepth"""
import sys
from fractions import Fraction as Fr
from rows import rows, good_classes
E=int(sys.argv[1]); maxI=int(sys.argv[2]); maxdepth=int(sys.argv[3]); MODE=2**E; inv3=pow(3,-1,MODE)
nu_lo=Fr(17,16)-Fr(1,409600); nu_hi=Fr(17,16)+Fr(1,409600); delta=Fr(1,1000)
ROWS=[r for r in rows(3)]
for r in ROWS: r['G']=good_classes(r['P'],E)
Q=lambda x:(x**3-x)//6
def roots(nmod, bits):   # odd roots r == +1, -1 mod 4 of Q(r) == nmod (mod 2^bits)
    out={}
    for s in (1,-1):
        P=lambda v:(8*v**3+s*6*v*v+v)//3
        v=0
        for b in range(bits-2):
            if (P(v)-nmod//4)%(1<<(b+1)): v+=1<<b
        out[s]=(4*v+s)%(1<<bits)
    return out
def valid_shots(t1,t2):
    """size-valid (i,row,m,q) on tau in [t1,t2] (dyadic cell of level >= maxI so floor(2^i tau) is constant)"""
    out=[]
    for i in range(maxI+1):
        q=int(t1*2**i); f1=t1*2**i-q; f2=t2*2**i-q
        for m in range(0,60):
            r1=f1+m; r2=f2+m
            if r1**3/6>8**i*nu_hi+1: break
            for row in ROWS:
                W=row['m']**3; A=Fr(row['A'],3)
                gmin=8**i*nu_lo-A-r2**3/6; gmax=8**i*nu_hi-A-r1**3/6
                if gmin>=0 and gmax<=W-delta: out.append((i,row,m,q))
    return out
def cover_sign(a):
    """returns list of (cell, uncovered mu set) for one sign with root a = r_s mod 2^(E+1)"""
    holes=[]
    def rec(t1,t2,depth,todo):
        S=valid_shots(t1,t2); unc=set(todo)
        for (i,row,m,q) in S:
            if not unc: break
            mp=m-q; c=(-inv3*mp*((3*a*a-1)//2)+inv3*row['B'])%MODE
            unc={mu for mu in unc if ((2**i*mu+c)%MODE) not in row['G']}
        if not unc: return
        if depth>=maxdepth: holes.append(((t1,t2),frozenset(unc))); return
        mid=(t1+t2)/2; rec(t1,mid,depth+1,unc); rec(mid,t2,depth+1,unc)
    L=2**maxI
    for c in range(L): rec(Fr(c,L),Fr(c+1,L),0,range(MODE))
    return holes
results=[]
for jj in range(512):
    r0c=88+1728*jj
    nmod=Q(r0c)%2**14
    assert nmod%4==0
    rt=roots(nmod,E+1+2)
    hp=cover_sign(rt[1]%2**(E+1)); hm=cover_sign(rt[-1]%2**(E+1))
    status='covered' if (not hp or not hm) else 'NOT certified'
    results.append((jj,r0c,status,len(hp),len(hm)))
    if status!='covered' or jj<3:
        print(f"r0 == {r0c} mod {2**15*27}: + sign uncovered cells {len(hp)}, - sign uncovered cells {len(hm)} -> {status}")
        if status!='covered':
            print("   + sign first holes:",[((float(c[0]),float(c[1])),sorted(u)[:6]) for c,u in hp[:2]])
            print("   - sign first holes:",[((float(c[0]),float(c[1])),sorted(u)[:6]) for c,u in hm[:2]])
nc=sum(1 for x in results if x[2]=='covered')
print(f"\nE={E}, maxI={maxI}, depth={maxdepth}: subclasses r0 mod 2^15*27 certified {nc}/512")
import pickle; pickle.dump(results,open(f'oddcover_E{E}.pkl','wb'))
