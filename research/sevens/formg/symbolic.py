"""Steps 2-3 pilot: exact coverage test for ONE fixed even root t and one p-cell, over ALL residues of S.
Fixed list of relative scales (d,b): H = 2^(I+d) 3^b.  D = 2^(I+dmin), t < D the common even root (4 !| n),
n = Q(2t) + D*S, k_j = 2(t + jD), U_j = (Q(k_j) - Q(2t))/D (3U_j = j(12t^2-1) + 12 j^2 t D + 4 j^3 D^2),
R0 = sum 2Q(c_i H), h = H/D, and  D(S - U_j) - R0 = H*m  <=>  S = U_j + R0/D + h*m.
A triple (scale, frame, j) certifies every S in the p-cell for which:
  window:  0 <= m <= cmin^3 H^2  for ALL S of the cell ("always"; partial windows are reported, not used),
  class:   lam*m mod K_r forced and the Legendre class of f*m decided safe modulo lcm(K_r, 2^P),
so its allowed set is {S = U_j + R0/D + h*m0 (mod h*M') : m0 allowed mod M'}.
DFS over S mod 5 * 3^B * 2^A (A, B large enough for every triple) finds an uncovered residue or proves none."""
import sys, itertools
from fractions import Fraction as F
from math import gcd
from rules2 import load_raw, R0, Q, icbrt
from rulecert import safe_class, v2
sys.setrecursionlimit(10000)
raw=load_raw()
def lcm(a,b): return a*b//gcd(a,b)
def build(I,t,pcell,scales,P=6,frames=None):
    dmin=min(d for d,b in scales); D=1<<(I+dmin); assert t<D
    q0=Q(2*t); g=1<<I
    nlo=pcell[0]*g**3; nhi=pcell[1]*g**3
    Slo=-(-(nlo-q0)//D); Shi=(nhi-q0)//D; Slo=int(Slo); Shi=int(Shi)
    triples=[]; partial=0
    for (d,b) in scales:
        H=(1<<(I+d))*3**b; h=H//D
        for fr in (frames or raw):
            c=fr['c']; R=R0(c,H); assert R%D==0
            cap=fr['cmin']**3*H*H
            # j range: r = D(S-U_j) in [R, R + cap*H] for some S in cell -> Q(k) in [nlo-R-cap*H, nhi-R]
            kL=icbrt(6*max(int(nlo)-R-cap*H,0)); kU=icbrt(6*max(int(nhi)-R,0))+2
            jL=max(0,(kL//2-t)//D-1); jU=(kU//2-t)//D+1
            Mp=lcm(fr['K'],1<<P)
            allowed=[m0 for m0 in range(Mp) if (fr['lam']*m0)%fr['K'] in fr['forced'] and safe_class(fr['f']*m0, v2(fr['f']*Mp))]
            if not allowed: continue
            for j in range(jL,jU+1):
                k=2*(t+j*D); Uj=(Q(k)-q0)
                if Uj%D: raise SystemExit('U_j not integral')
                Uj//=D
                mlo=(D*(Slo-Uj)-R); mhi=(D*(Shi-Uj)-R)
                if mhi<0 or mlo>cap*H: continue           # never in window
                if mlo<0 or mhi>cap*H: partial+=1; continue   # partial: not used for certification
                base=Uj+R//D; MT=h*Mp
                triples.append((MT,frozenset((base+h*m0)%MT for m0 in allowed),(d,b,fr['name'],j)))
    return D,Slo,Shi,triples,partial
def dfs_cover(triples):
    """Is every S (mod L) in some allowed set?  Returns None if covered, else an uncovered residue (S0, L)."""
    L=1
    for MT,_,_ in triples: L=lcm(L,MT)
    # factor L
    e2=v2(L); e3=0; x=L>>e2
    while x%3==0: x//=3; e3+=1
    rest=x
    digits=[('r',rest)]+[('3',3)]*e3+[('2',2)]*e2
    def decided(mod_known):
        return [tr for tr in triples if mod_known%tr[0]==0]
    best=[None]
    def rec(level,res,mod):
        for MT,al,_ in triples:
            if mod%MT==0 and (res%MT) in al: return True
        if level==len(digits): best[0]=(res,mod); return False
        kind,p=digits[level]
        for a in range(p):
            nres=res+mod*a if True else None
            if not rec(level+1,nres,mod*p): return False
        return True
    # mixed-radix enumeration: res is built as sum of digit*mod (valid CRT-free mixed radix representation)
    ok=rec(0,0,1)
    return None if ok else best[0]
if __name__=='__main__':
    I=int(sys.argv[1]); nref=int(sys.argv[2]); bmax=int(sys.argv[3]); dlo=int(sys.argv[4]); dhi=int(sys.argv[5])
    scales=[(d,b) for b in range(bmax+1) for d in range(dlo-2*b,dhi-b+1) if 2**(I+d)*3**b>=2**(I+dlo) and 2**(I+d)*3**b<=2**(I+dhi)]
    dmin=min(d for d,b in scales)
    def even_root(n,i):
        t=0
        for bb in range(i):
            if (Q(2*t)-n)%(1<<(bb+1)): t+=1<<bb
        return t
    t=even_root(nref,I+dmin)
    print('list (d,b):',scales,' dmin',dmin,' t',t,flush=True)
    D,Slo,Shi,tr,part=build(I,t,(F(136),F(136)+F(1,64)),scales)
    print('scales',len(scales),'D=2^',D.bit_length()-1,'S-range width',Shi-Slo,'triples',len(tr),'partial',part,flush=True)
    res=dfs_cover(tr)
    print('RESULT:', 'covered for all S' if res is None else f'uncovered residue S = {res[0]} (mod {res[1]})')
