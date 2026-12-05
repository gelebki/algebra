"""Untrusted branch-and-bound search for a scale-free certificate tree, class 4|n, pure 2-power centres
h = 2^e H (e = 0..4), forms/rules from rules.RULES.

State (sound over-approximation; every n with 4|n, a >= 26 lies in exactly one leaf):
  tau = n/H^3 in [T1,T2];  f0 in [A1,A2], fp in [B1,B2]  (f_i = (omega_i mod H)/H);
  cs = f0+fp+fm in {1,2} (decided once needed);  fm = cs - f0 - fp;
  O0, Op : low bits of Omega_i = omega_i >> a  (Omega_m = -cs - O0 - Op, exact 2-adically);
  ell = n mod 2^L  (gives omega_i mod 2^(L or L+1) via roots2);
  a mod 6, n mod 3, rho0, rhop = (omega_i mod H) mod 9;  rhom = cs*H - rho0 - rhop (mod 9).
Candidate (e,F,i,k): w = (omega_i mod 2^(a+e+d)) + k 2^(a+e+d), d = 1 (even root), 0 (odd roots).
  W = w/H = f_i + (Omega_i mod 2^(e+d)) + k 2^(e+d);  U = 2^d (k - (Omega_i >> (e+d)));
  m = Sc/3 - U p_i  (mod 2^s),  p_i = (3 omega_i^2 - 1)/6.
Window certain:  W_hi^3/6 <= tau_lo - g j^3 - EPS  and  W_lo^3/6 >= tau_hi - (g+lam) j^3 + EPS."""
from fractions import Fraction as Fr
from menu import Q, roots2
from rules import RULES, rule_status
import sys
sys.setrecursionlimit(100000)
EPS=Fr(1,2**40)
CEN=[(e,F) for e in range(5) for F in [(1,1,1),(1,2,2),(1,1,2),(2,3,6)]]
RL={F:[r for r in RULES if r[1]==F] for F in set(r[1] for r in RULES)}

class Box:
    __slots__=('T','f0','fp','cs','O','ell','L','a6','n3','rho')
    def __init__(s,**kw):
        for k in Box.__slots__: setattr(s,k,kw.get(k))
    def copy(s,**kw):
        d={k:getattr(s,k) for k in Box.__slots__}; d.update(kw); return Box(**d)

def fint(B,i):
    if i==0: return B.f0
    if i==1: return B.fp
    if B.cs is None: return None
    return (B.cs-B.f0[1]-B.fp[1], B.cs-B.f0[0]-B.fp[0])
def Omega(B,i):
    """(value, nbits) of Omega_i"""
    if i<2: return B.O[i]
    if B.cs is None: return (0,0)
    (v0,n0),(v1,n1)=B.O; nb=min(n0,n1)
    return ((-B.cs-v0-v1)%(2**nb), nb)
def lowroot(B,i):
    """(omega_i mod 2^q, q) from ell = n mod 2^L"""
    if B.L<3: return (None,0)
    R=roots2(B.ell,B.L)          # mod 2^(L+1)
    if i==0:
        r=[x for x in R if x%2==0]; assert len(r)==1; return (r[0],B.L+1)
    want=1 if i==1 else 3
    r=sorted(set(x%(2**B.L) for x in R if x%4==want)); assert len(r)==1,(B.ell,B.L,R); return (r[0],B.L)
INV3={}
def inv3(s):
    if s not in INV3: INV3[s]=pow(3,-1,2**s)
    return INV3[s]

def evaluate(B,e,F,i,k,rule):
    """returns ('ok',None) | ('dead',None) | ('need',what)"""
    name,_,lam,_,_=rule
    j=2**e; g=Fr(sum(c**3 for c in F),3); d=1 if i==0 else 0
    fi=fint(B,i)
    if fi is None: return ('need','cs')
    v,nb=Omega(B,i)
    if i==2 and B.cs is None: return ('need','cs')
    if nb<e+d: return ('need',('O',i))
    base=v%(2**(e+d)); Wlo=fi[0]+base+k*2**(e+d); Whi=fi[1]+base+k*2**(e+d)
    up=B.T[0]-g*j**3-EPS; lo=B.T[1]-(g+lam)*j**3+EPS
    if Wlo**3/6>B.T[1]-g*j**3+EPS: return ('dead',None)
    if Whi**3/6<B.T[0]-(g+lam)*j**3-EPS: return ('dead',None)
    winok=(Whi**3/6<=up) and (Wlo**3/6>=lo)
    # residue of m mod 2^s
    q_w=nb-(e+d)               # known bits of Omega>>(e+d)
    lr,q=lowroot(B,i)
    sp=min(q_w+d, (q-1) if i>0 else q)   # bits of U known: q_w+d ; p known mod 2^(q-1) (odd) / even root: U p0=(U/2)(3w0^2-1)/3 known mod 2^q
    sp=min(sp,12)
    Sc=sum(F)
    if sp<=0: r2=0; s=0
    else:
        s=sp; M=2**s
        hi=(v>>(e+d)) % M
        Uv=(2**d*(k-hi))%(2**(s+1))
        if i==0:
            m=(Sc*inv3(s) - (Uv//2)*((3*lr*lr-1)*inv3(s)))%M
        else:
            p=((3*lr*lr-1)//2*inv3(s))%M
            m=(Sc*inv3(s) - Uv*p)%M
        r2=m
    # mod 3
    r3=None
    if name in ('B111','F236'):
        if B.a6 is None: return ('need','a6')
        if B.n3 is None: return ('need','n3')
        if B.cs is None: return ('need','cs')
        Hm=pow(2,B.a6,9); rho=B.rho
        if i<2 and rho[i] is None: return ('need',('rho',i))
        if i==2 and (rho[0] is None or rho[1] is None): return ('need',('rho',0 if rho[0] is None else 1))
        ri=rho[i] if i<2 else (B.cs*Hm-rho[0]-rho[1])%9
        w9=(ri+Hm*(base+k*2**(e+d)))%9
        h9=(Hm*pow(2,e,9))%9
        C3=sum(((c**3*h9**3-c*h9)%9)//3 for c in F)%3 * 2 % 3  # 2Q(ch)= (c^3h^3-ch)/3
        # careful: 2Q(ch) = (c^3 h^3 - c h)/3 exactly; mod 3 via (.. mod 9)/3
        C3=sum((((c**3*h9**3-c*h9)%9)//3) for c in F)%3
        Qw=((w9**3-w9)%18)//6 if False else (((w9**3-w9)//6)%3)
        r3=((B.n3-C3-Qw)*(h9%3))%3
        # h^{-1} = h mod 3 since h = +-1 mod 3
    st=rule_status(name,r2,s,r3 if r3 is not None else 0) if s>0 else 'poss'
    if r3 is None and name in ('B111','F236'): st='poss'
    if st=='bad': return ('dead',None)
    if st=='poss' and s>=12: return ('dead',None)
    if st=='def' and winok: return ('ok',None)
    if not winok:
        # continuous need: which interval makes the window uncertain
        return ('need',('cont',i))
    return ('need',('O',i) if q_w+d<=q-1 else 'ell')

def kmax(B,e,F,i):
    fi=fint(B,i); g=Fr(sum(c**3 for c in F),3); j=2**e
    top=B.T[1]-g*j**3
    if top<0: return -1
    Wmax=(6*float(top))**(1/3)+1e-9
    d=1 if i==0 else 0
    return int((Wmax)//(2**(e+d)))+1

def cands(B):
    out=[]
    for e,F in CEN:
        for rule in RL[F]:
            for i in range(3):
                for k in range(0,kmax(B,e,F,i)+1):
                    out.append((e,F,i,k,rule))
    return out

STATS={'leaves':0,'fail':0,'nodes':0}
FAILS=[]
def split(B,what,fails_ok=True):
    """children boxes for refinement 'what'"""
    if what=='cs':
        # f0+fp <1 -> cs=1 ; >1 -> cs=2 ; split f0/fp if straddling
        lo=B.f0[0]+B.fp[0]; hi=B.f0[1]+B.fp[1]
        if hi<=1: return [B.copy(cs=1)]
        if lo>=1: return [B.copy(cs=2)]
        return bisect_f(B, 0 if B.f0[1]-B.f0[0]>=B.fp[1]-B.fp[0] else 1)
    if what=='a6': return [B.copy(a6=x) for x in range(6)]
    if what=='n3': return [B.copy(n3=x) for x in range(3)]
    if what=='ell':
        return [B.copy(ell=B.ell+b*2**B.L, L=B.L+1) for b in (0,1)]
    kind=what[0]
    if kind=='O':
        i=what[1]
        if i==2:  # extend the shorter of O0,Op
            i=0 if B.O[0][1]<=B.O[1][1] else 1
        v,nb=B.O[i]
        out=[]
        for b in (0,1):
            O=list(B.O); O[i]=(v+b*2**nb,nb+1); out.append(B.copy(O=tuple(O)))
        return out
    if kind=='rho':
        i=what[1]; out=[]
        for x in range(9):
            r=list(B.rho); r[i]=x; out.append(B.copy(rho=tuple(r)))
        return out
    if kind=='cont':
        i=what[1]
        # bisect tau or the f interval, whichever is wider relative
        wt=(B.T[1]-B.T[0])/64; wf=(B.f0 if i==0 else B.fp if i==1 else None)
        if i==2:
            wf0=B.f0[1]-B.f0[0]; wfp=B.fp[1]-B.fp[0]
            if max(wf0,wfp)>wt: return bisect_f(B, 0 if wf0>=wfp else 1)
            return bisect_T(B)
        if wf[1]-wf[0]>wt: return bisect_f(B,i)
        return bisect_T(B)
def bisect_T(B):
    a,b=B.T; c=(a+b)/2; return [B.copy(T=(a,c)),B.copy(T=(c,b))]
def bisect_f(B,i):
    a,b=(B.f0 if i==0 else B.fp); c=(a+b)/2
    if i==0: return [B.copy(f0=(a,c),cs=None if B.cs is None else B.cs),B.copy(f0=(c,b))]
    return [B.copy(fp=(a,c)),B.copy(fp=(c,b))]

MINW=Fr(1,2**14)
ROOTT=[None]
def volume(B):
    v=float((B.T[1]-B.T[0])/(ROOTT[0][1]-ROOTT[0][0]))*float(B.f0[1]-B.f0[0])*float(B.fp[1]-B.fp[0])
    v*=2.0**(-(B.O[0][1]+B.O[1][1]))*2.0**(-(B.L-2))
    if B.a6 is not None: v/=6
    if B.n3 is not None: v/=3
    for r in B.rho:
        if r is not None: v/=9
    return v
def solve(B,depth=0,maxdepth=60):
    STATS['nodes']+=1
    best=None
    needs=[]
    for c in cands(B):
        st,what=evaluate(B,*c)
        if st=='ok':
            STATS['leaves']+=1
            STATS['vol']=STATS.get('vol',0)+volume(B)
            return ('leaf',c)
        if st=='need':
            # skip continuous needs on tiny boxes
            if isinstance(what,tuple) and what[0]=='cont':
                if (B.T[1]-B.T[0])<MINW*64 and max(B.f0[1]-B.f0[0],B.fp[1]-B.fp[0])<MINW: continue
            needs.append((c,what))
    if not needs or depth>=maxdepth:
        STATS['fail']+=1; FAILS.append(B); return ('fail',None)
    from collections import Counter
    cnt=Counter()
    for c,w in needs:
        key=w if not (isinstance(w,tuple) and w[0]=='O' and w[1]==2) else ('O',0 if B.O[0][1]<=B.O[1][1] else 1)
        cnt[key]+=1
    what=max(cnt.items(),key=lambda kv:(kv[1], 0 if (isinstance(kv[0],tuple) and kv[0][0]=='cont') else 1))[0]
    kids=split(B,what)
    if len(kids)==1:
        return solve(kids[0],depth,maxdepth)
    return ('split',what,[solve(K,depth+1,maxdepth) for K in kids])

def root(T1,T2):
    ROOTT[0]=(Fr(T1),Fr(T2))
    return Box(T=(Fr(T1),Fr(T2)),f0=(Fr(0),Fr(1)),fp=(Fr(0),Fr(1)),cs=None,O=((0,0),(0,0)),
               ell=0,L=2,a6=None,n3=None,rho=(None,None))
