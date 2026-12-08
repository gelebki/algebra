"""Joint odd-lift cover of the REPORT22 subclass with the (3,4,4) row included through its exact 3-adic data.
Parameters of a target (k == 1 mod 18, r0 == 88 mod 1728, R0 == 150 mod 288, frozen hole):
  tau_+ = r_+/h in [0,1)          (r_+ the odd root == 1 mod 4 in [0,h));
  tau_- determined:  r_- = h - r0 - r_+  if tau_+ < 1-2t, else 2h - r0 - r_+   [proved: r_+ + r_- == -r0 mod h]
  mu_+, mu_- = R_h^(+-) mod 2^E   INDEPENDENT free parameters (sufficient cover);
  rho3 = r_+ mod 27                free parameter; then r_- mod 27 is determined (above), and for every shot the lifted
                                   index is r = r_s + m' g, m' = m - floor(2^i tau_s), so r mod 54 is known (r odd).
  M mod 9 for a (3,4,4) shot = (n - C - Q(r)) g^{-1} mod 9, with n mod 9 = Q(r0)+h R0 fixed by the class
  (r0 == 34 mod 54, R0 == 6 mod 9, h == 2 mod 54, g = 2^{k-i} == 2^{1-i} mod 27).
  M mod 2^E from the validated 2-adic formula (for i >= 2 the mod-4 part does not depend on mu).
(3,4,4) passes if M == 0,3 mod 4 and M mod 9 not in {0,6} (sufficient; == 0 counted as failure).
Other rows: 2-adic good classes exactly as oddcover2.py.  Size: exact rational interval bounds as oddcover2.py.
A target escapes only if BOTH signs fail; a cell is certified when no (rho3, mu_+, mu_-) escapes on it.
Usage: cover3.py E maxI maxdepth"""
import sys
from fractions import Fraction as Fr
from rows import rows, good_classes
E=int(sys.argv[1]); maxI=int(sys.argv[2]); maxdepth=int(sys.argv[3])
MODE=2**E; inv3=pow(3,-1,MODE); FULL=(1<<MODE)-1
nu_lo=Fr(17,16)-Fr(1,409600); nu_hi=Fr(17,16)+Fr(1,409600); delta=Fr(1,1000)
tlo=Fr(1,128)-Fr(1,1440000); thi=Fr(1,128)+Fr(1,1440000)
Q=lambda x:(x**3-x)//6
ROWS=rows(3); ROWS.append(dict(t=(3,4,4),A=155,B=11,m=3,P=None))
for r in ROWS[:-1]: r['G']=good_classes(r['P'],E)
I344=len(ROWS)-1
# 3-adic constants of the class
R0_9=150%9; r0_54=88%54; h_54=2                     # 2^k mod 54 for k == 1 mod 18 (2^18 == 1 mod 27)
assert pow(2,1+18*3,54)==2
n9=(Q(r0_54)+h_54*R0_9)%9
KK=1
def g54(i): return pow(2,KK+54-i,54)              # g = 2^{k-i} mod 54, k == KK mod 18 (k >= 55 or period)
def M9(i,r54):
    g=g54(i); C=2*Q(3*g)+4*Q(4*g)
    return ((n9-C-Q(r54))*pow(g,-1,9))%9
def roots(nmod,bits):
    out={}
    for s in (1,-1):
        P=lambda v:(8*v**3+s*6*v*v+v)//3
        v=0
        for b in range(bits-2):
            if (P(v)-nmod//4)%(1<<(b+1)): v+=1<<b
        out[s]=(4*v+s)%(1<<bits)
    return out
SC={}
def valid_shots(t1,t2):
    """size-valid shots on tau in [t1,t2]; requires floor(2^i tau) constant on the interval for i <= maxI"""
    key=(t1,t2)
    if key in SC: return SC[key]
    out=[]
    for i in range(maxI+1):
        q=int(t1*2**i); f1=t1*2**i-q; f2=t2*2**i-q; assert f2<=1
        for m in range(0,80):
            r1=f1+m; r2=f2+m
            if r1**3/6>8**i*nu_hi+60: break
            for ri,row in enumerate(ROWS):
                W=row['m']**3; A=Fr(row['A'],3)
                gmin=8**i*nu_lo-A-r2**3/6; gmax=8**i*nu_hi-A-r1**3/6
                if gmin>0 and gmax<=W-delta: out.append((i,ri,m-q))
    SC[key]=out; return out
MC={}
def goodmask(i,ri,c):
    key=(i,ri,c)
    if key not in MC:
        G=ROWS[ri]['G']; MC[key]=sum(1<<mu for mu in range(MODE) if (2**i*mu+c)%MODE in G)
    return MC[key]
def side(t1,t2,a):
    """for one sign on tau-interval [t1,t2] (no dyadic crossing): (mask of mu not covered by 2-adic rows,
       list of (3,4,4) shots as (i, mp, M mod 4))"""
    w=((3*a*a-1)//2)%MODE; unc=FULL; s344=[]
    for (i,ri,mp) in valid_shots(t1,t2):
        c=(-inv3*mp*w+inv3*ROWS[ri]['B'])%MODE
        if ri==I344:
            if i>=2: s344.append((i,mp,c%4))
        else: unc&=~goodmask(i,ri,c)
    return unc,s344
def split_dyadic(u1,u2):
    L=2**maxI; pts=sorted(set([u1,u2]+[Fr(j,L) for j in range(L+1) if u1<Fr(j,L)<u2])); return list(zip(pts,pts[1:]))
def r54(r27,parity_odd=True):
    return r27 if r27%2==1 else r27+27
def passes344(shots,rho27):
    for (i,mp,m4) in shots:
        if m4 not in (0,3): continue
        g=g54(i); r=r54((rho27+mp*g)%27)
        if M9(i,r) not in (0,6): return True
    return False
def cell_escapes(t1,t2,ap,am):
    """returns set of rho3 (r_+ mod 27) for which some (mu+,mu-) escapes on tau_+ in [t1,t2], or None if split needed"""
    up,sp=side(t1,t2,ap)
    if not up: return set()
    if t1<1-2*thi<t2 or t1<1-2*tlo<t2: return None
    Ep=1 if t2<=1-2*thi else 2
    u1=Ep-2*thi-t2; u2=Ep-2*tlo-t1          # tau_- interval
    esc=set()
    pieces=[side(x,y,am) for (x,y) in split_dyadic(u1,u2)]
    for rho in range(27):
        if passes344(sp,rho): continue
        rm=(Ep*h_54-r0_54-rho)%27             # r_- = Ep h - r0 - r_+ (mod 27)
        for (um,smn) in pieces:
            if um and not passes344(smn,rm): esc.add(rho); break
    return esc
def cover_class(ap,am):
    holes=[]
    def rec(t1,t2,d):
        e=cell_escapes(t1,t2,ap,am)
        if e is not None and not e: return
        if d>=maxdepth: holes.append(((t1,t2),e)); return
        mid=(t1+t2)/2; rec(t1,mid,d+1); rec(mid,t2,d+1)
    L=2**maxI
    for c in range(L): rec(Fr(c,L),Fr(c+1,L),0)
    return holes
if __name__=="__main__":
    pairs={}
    for jj in range(512):
        r0c=88+1728*jj; rt=roots(Q(r0c)%2**14,E+3)
        pairs.setdefault((rt[1]%2**(E+1),rt[-1]%2**(E+1)),[]).append(r0c)
    print(f"E={E} maxI={maxI} depth={maxdepth}: distinct (a+,a-) root classes: {len(pairs)}")
    allok=True
    for (ap,am),lst in sorted(pairs.items()):
        H=cover_class(ap,am); allok&= not H
        print(f"  a+={ap} a-={am} ({len(lst)} r0 classes mod 2^15*27): uncovered cells {len(H)}"+
              (f"; first {[(float(c[0]),float(c[1]),sorted(e) if e is not None else 'straddle') for c,e in H[:4]]}" if H else " -> CERTIFIED"))
    print("ALL CERTIFIED" if allok else "NOT all certified")
