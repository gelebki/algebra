"""REPORT25: the whole 3-adic tower on F at fixed depth i <= 12.
Menu: d = 3^a (a = 0..7; a >= 8 impossible, cutoff.py), i <= 12, the 21 frozen rows, standard box + REPORT18
extension, every integral singleton (n == 2 mod 4: r = r0 + 2^(k-i+1) s, s in Z, r >= 0).
F: k == 6 mod 18, k >= 44, (R0, r0) == (R0*, r0*) mod W_F = 27*4^12*16, |nu-nu*|, |t-t*| <= 1e-5.

Separation of variables (exact):
  * geometry: decided once on the box by exact rational intervals (status box / ext / edge / out);
  * 2-adic: L*M = N(R0,r0,h,s) with L = 3^(a+1) 4^i; on F, (R0,r0) mod 2^28 are fixed and 2^28 | h, so
    M mod 2^(28-2i) is the SAME for every member (given integrality): each shot's 2-adic verdict is fixed;
  * 3-adic: integrality <=> 3^(a+1) | N, and M mod 3^b (needed for (3,4,4) and the REPORT18 mod-3 test) are
    functions of (R0, r0, h) mod 3^(a+1+b).
Tree: a node fixes (R0, r0) mod 3^j and k mod 2*3^(j-1) (=> h mod 3^j), j >= 3 (root = F).  27 children per level.
Node verdict: PASS (some shot decided to work), HOLE (every shot decided to fail), REFINE (a 3-adic test needs more
digits), UNDECIDED-2 (an integral shot whose 2-adic verdict is undetermined on F, or an edge shot that might work).
Usage: tower.py AMAX JMAX"""
import sys, math
from fractions import Fraction as Fr
from shots import ROWS, Nval, crit344, is122, v2, Q
AMAX=int(sys.argv[1]); JMAX=int(sys.argv[2])
I=12; KMIN=44; KSTAR=60
n0=2069062014389201055262519777682414630002857223679751566
r0s=1488277600439486316; R0s=1318083594854942206765778343768321936
nus=Fr(n0,2**180); ts=Fr(r0s,2**61); D=Fr(1,100000)
nu_lo,nu_hi=nus-D,nus+D; t_lo,t_hi=ts-D,ts+D
B2=28                                   # 2-adic precision fixed on F: (R0, r0) mod 2^28, 2^28 | h
# ---------------- geometry ----------------
def geometry():
    out=[]
    for a in range(AMAX+1):
        d=3**a
        for i in range(I+1):
            gmin2=(d*2**(KMIN-i))**2
            for ri,row in enumerate(ROWS):
                m3=row['m']**3; ext=is122(row['t']); Wtop=Fr(3,2)*m3 if ext else Fr(m3)
                X_lo=8**i*nu_lo/d**3-Fr(row['A'],3); X_hi=8**i*nu_hi/d**3-Fr(row['A'],3)
                if X_hi+(Fr(row['B'],3)+100)/gmin2<0: continue          # cutoff (n >= C)
                rlo=(6*max(0.0,float(X_lo-Wtop-1)))**(1/3); rhi=(6*float(X_hi+1))**(1/3)
                s_lo=max(math.floor((rlo*d-float(2**(i+1)*t_hi))/2)-2, math.floor(-float(2**(i+1)*t_hi)/2)-1)
                s_hi=math.ceil((rhi*d-float(2**(i+1)*t_lo))/2)+2
                for s in range(s_lo,s_hi+1):
                    rho_lo=(2**(i+1)*t_lo+2*s)/d; rho_hi=(2**(i+1)*t_hi+2*s)/d
                    if rho_hi<0: continue
                    # explicit boundary checks of the enumeration range: the neighbours must be strictly out
                    G_lo=X_lo-rho_hi**3/6; G_hi=X_hi-rho_lo**3/6+(Fr(row['B'],3)+abs(rho_hi)/6)/gmin2
                    if rho_lo<0: st='edge'
                    elif G_hi<0 or G_lo>Wtop: continue
                    elif G_lo>=0 and G_hi<=m3: st='box'
                    elif ext and G_lo>m3 and G_hi<=Wtop: st='ext'
                    else: st='edge'
                    out.append(dict(a=a,i=i,ri=ri,row=row,s=s,st=st,G=(float(G_lo),float(G_hi))))
    return out
def range_ok():
    """boundary audit: for every (a,i,row) the first s below and above the enumerated range is strictly outside the
    widest window (exact)."""
    bad=0
    for a in range(AMAX+1):
        d=3**a
        for i in range(I+1):
            for row in ROWS:
                X_lo=8**i*nu_lo/d**3-Fr(row['A'],3); X_hi=8**i*nu_hi/d**3-Fr(row['A'],3)
                Wtop=Fr(3,2)*row['m']**3
                if X_hi<-1: continue
                rlo=(6*max(0.0,float(X_lo-Wtop-1)))**(1/3); rhi=(6*float(X_hi+1))**(1/3)
                s_lo=max(math.floor((rlo*d-float(2**(i+1)*t_hi))/2)-2, math.floor(-float(2**(i+1)*t_hi)/2)-1)
                s_hi=math.ceil((rhi*d-float(2**(i+1)*t_lo))/2)+2
                for s in (s_lo-1,s_hi+1):
                    rho_lo=(2**(i+1)*t_lo+2*s)/d; rho_hi=(2**(i+1)*t_hi+2*s)/d
                    if rho_hi<0: continue                       # r < 0 for every member
                    if s==s_lo-1 and rho_lo>=0 and X_lo-rho_hi**3/6<=Wtop+1: bad+=1
                    if s==s_hi+1 and X_hi-rho_lo**3/6+1>=0: bad+=1
                # monotonicity: G decreases in s, so everything beyond the neighbours is out as well
    return bad
# ---------------- 2-adic verdicts (fixed on F) ----------------
h2=1<<KSTAR      # any h with 2^28 | h gives the same N mod 2^28
def two_adic(sh):
    a,i,row,s=sh['a'],sh['i'],sh['row'],sh['s']; L3=3**(a+1); b=B2-2*i
    N=Nval(R0s,r0s,h2,3**a,i,row['A'],row['B'],s)
    assert N%(4**i)==0                                  # 2-adic part of integrality is automatic
    c=((N>>(2*i))*pow(L3,-1,2**b))%(2**b)               # M mod 2^b
    t=row['t']
    if t==(3,4,4):
        if c%4 not in (0,3): return 'dead',c,b
        return ('edge' if sh['st']=='edge' else 'pass344'),c,b       # 3-adic part decided in the tree
    sc=v2(t[0])
    verdicts=[]
    # standard criterion
    if c%(1<<sc): std='dead'
    elif v2(c)>b-3: std='undet'
    else: std='pass' if row['P'](c) else 'dead'
    if sh['st']=='box': return std,c,b
    # extension (REPORT18): 2^sc | M, M' == 2 mod 4 (2-adic), M' !== 1 mod 3 (3-adic, checked in the tree)
    if c%(1<<sc) or (c>>sc)%4!=2: e='dead'
    else: e='pass3'                                     # still needs the mod-3 test
    if sh['st']=='ext': return e,c,b
    # edge: may be in the box or (122) in the extension or out
    if std=='dead' and e=='dead': return 'dead',c,b
    return 'edge',c,b
# ---------------- 3-adic tree ----------------
def shot_state(sh,R,r,hm,j):
    """state of one shot on a node; returns 'pass','fail','refine' """
    a,i,row,s=sh['a'],sh['i'],sh['row'],sh['s']; v=sh['v2']
    e=a+1; mod=3**j
    N=Nval(R,r,hm,3**a,i,row['A'],row['B'],s)%mod
    if N%(3**min(e,j)): return 'fail'                   # non-integral (decided)
    if j<e: return 'refine'
    if v=='pass': return 'pass'          # 2-adic rows: the criterion depends on 2-adic data only
    if v=='dead': return 'fail'
    if v=='undet': return 'undet'
    if v=='edge': return 'edge'
    # need M mod 3^b: M = N / (3^e 4^i)
    known=j-e
    M3=((N//3**e)*pow(4**i,-1,3**max(known,1)))%(3**max(known,1)) if known>0 else None
    if v=='pass3':                                      # REPORT18 extension: M' = M/2^sc !== 1 mod 3
        if known<1: return 'refine'
        sc=v2(row['t'][0]); return 'fail' if (M3*pow(2,-sc,3))%3==1 else 'pass'
    assert v=='pass344' and row['t']==(3,4,4)
    if True:                                            # 2-adic ok; 3-adic: strip 9's, then != 6 mod 9
        x=M3; kn=known
        while kn>=2 and x%9==0: x//=9; kn-=2
        if kn<2:
            return 'refine'
        return 'fail' if x%9==6 else 'pass'
    raise ValueError(v)
def children(R,r,kph,j):
    m=3**j; per=2*3**(j-1)
    for dr in range(3):
        for dR in range(3):
            for dk in range(3):
                yield R+dR*m, r+dr*m, kph+dk*per
stats={}
def solve(shots,j0=3):
    """weighted outcome fractions over F.  A child re-examines only the shots that were 'refine' at its parent:
    a shot decided 'fail' stays failed under refinement (non-integrality and residue verdicts only use digits
    already fixed), and 'undet'/'edge' are 2-adic or geometric and do not change with 3-adic digits."""
    res={'pass':Fr(0),'hole':Fr(0),'undet':Fr(0),'refine_cap':Fr(0)}; holes=[]; und=[]
    stack=[(R0s%27,r0s%27,KSTAR%18,3,Fr(1),tuple(range(len(shots))),())]
    nodes=0
    while stack:
        R,r,kph,j,w,pend,stuck=stack.pop(); nodes+=1
        mod=3**j; hm=pow(2,kph+2*3**(j-1)*10,mod)      # any k == kph mod 2*3^(j-1) gives this h mod 3^j
        newpend=[]; st=list(stuck); passed=False
        for idx in pend:
            x=shot_state(shots[idx],R%mod,r%mod,hm,j)
            if x=='pass': passed=True; break
            if x=='refine': newpend.append(idx)
            elif x in ('undet','edge'): st.append(idx)
        if passed: res['pass']+=w; continue
        if newpend:
            if j>=JMAX: res['refine_cap']+=w; und.append((R,r,kph,j,'cap',[shots[q]['key'] for q in newpend])); continue
            for c in children(R,r,kph,j): stack.append((*c,j+1,w/27,tuple(newpend),tuple(st)))
            continue
        if st: res['undet']+=w; und.append((R,r,kph,j,[shots[q]['key'] for q in st]))
        else: res['hole']+=w; holes.append((R,r,kph,j))
    return res,holes,und,nodes
if __name__=="__main__":
    G=geometry()
    print(f"AMAX={AMAX} JMAX={JMAX}: boundary audit violations {range_ok()}; geometric candidate shots {len(G)} "
          f"(box {sum(1 for x in G if x['st']=='box')}, ext {sum(1 for x in G if x['st']=='ext')}, edge {sum(1 for x in G if x['st']=='edge')})")
    for sh in G:
        sh['v2'],sh['c2'],sh['b2']=two_adic(sh)
    from collections import Counter
    print("2-adic verdicts by a:",{a:dict(Counter(x['v2'] for x in G if x['a']==a)) for a in range(AMAX+1)})
    live=[x for x in G if x['v2']!='dead']
    for x in live: x['key']=(x['a'],x['i'],x['row']['name'],x['s'],x['st'],x['v2'])
    print("shots not killed 2-adically:",[(x['a'],x['i'],x['row']['name'],x['s'],x['st'],x['v2']) for x in live])
    res,holes,und,nodes=solve(live)
    print(f"nodes {nodes}; fractions of F: pass {res['pass']} ({float(res['pass']):.6f}), HOLE {res['hole']} ({float(res['hole']):.6f}), "
          f"undecided {res['undet']}, refine-cap {res['refine_cap']}")
    print("holes (first 5):",holes[:5]); print("undecided (first 3):",und[:3])
    import pickle; pickle.dump(dict(res=res,holes=holes,und=und,live=[(x['a'],x['i'],x['row']['name'],x['s'],x['st'],x['v2']) for x in live]),open(f'tower_A{AMAX}_J{JMAX}.pkl','wb'))
