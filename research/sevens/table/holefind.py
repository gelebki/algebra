"""Search for an INTERIOR hole of the template table: a point (nu,t) at which every shot (i<=maxI, any j, every row)
has G at distance >= eta from its interval endpoints {0, m^3}, and a residue pair (R0 mod 2^N, r0 mod 2^N) for which
every geometrically valid shot lands in a residue class of M on which the row's criterion FAILS FOR EVERY MEMBER
(definitively bad; undetermined classes are not counted as failures).
Usage: python3 holefind.py K N maxI eta_num/eta_den grid_nu grid_t"""
import sys
from fractions import Fraction as Fr
from rows import rows, v2
K=Fr(sys.argv[1]); N=int(sys.argv[2]); maxI=int(sys.argv[3]); eta=Fr(sys.argv[4]); GN=int(sys.argv[5]); GT=int(sys.argv[6])
MOD=2**N; inv3=pow(3,-1,MOD)
ROWS=rows(3)
def status(P,c):
    """+1 good (P on every member of class c mod 2^N), -1 bad (P on no member), 0 undetermined"""
    if c!=0 and v2(c)<=N-3: return 1 if P(c) else -1
    return 0
for r in ROWS:
    r['T']=(-inv3*r['B'])%MOD; r['st']=[status(r['P'],c) for c in range(MOD)]
def shots_at(nu,t):
    V=[]; mind=None
    for i in range(maxI+1):
        x=t*2**i; q=int(x); tau=x-q
        # distance of t from dyadic points of level i (q must be locally constant)
        dd=min(tau,1-tau)/2**i
        if dd<=eta: return None,None
        for j in range(0,400):
            u=tau+j
            if Fr(4,3)*u**3 > 8**i*nu+10**4: break
            for r in ROWS:
                G=8**i*nu-Fr(4,3)*u**3-Fr(r['A'],3); m3=r['m']**3
                d=min(abs(G),abs(G-m3))
                if d<eta: return None,None
                if 0<G<m3: V.append((i,j,q,r,G))
    return V,True
found=[]
for p in range(GN):
    nu=K+7*K*Fr(2*p+1,2*GN)
    for s in range(GT):
        t=Fr(2*s+1,2*GT)
        V,ok=shots_at(nu,t)
        if not ok: continue
        for R0 in range(MOD):
            for a in range(0,MOD,2):
                allbad=True
                for (i,j,q,r,G) in V:
                    R=(2**i*R0+inv3*(q-j)*(3*a*a-1))%MOD
                    if r['st'][(R-r['T'])%MOD]!=-1: allbad=False; break
                if allbad:
                    found.append((nu,t,R0,a,V)); break
            if found and found[-1][0]==nu and found[-1][1]==t: break
        if found: break
    if found: break
if not found: print("no interior hole on this grid"); sys.exit()
nu,t,R0,a,V=found[0]
print(f"first interior hole on the grid: nu={nu} ({float(nu):.6f}), t={t} ({float(t):.6f}), R0 = {R0} mod {MOD}, r0 = {a} mod {MOD}")
print(f"valid shots at this point ({len(V)}):")
for (i,j,q,r,G) in V:
    R=(2**i*R0+inv3*(q-j)*(3*a*a-1))%MOD; M=(R-r['T'])%MOD
    print(f"   i={i} j={j} row={r['t']} G={float(G):.4f} (of m^3={r['m']**3})  M = {M} mod {MOD}  -> criterion fails on the whole class")
import pickle; pickle.dump(found[0][:4],open("interior_hole.pkl","wb"))
