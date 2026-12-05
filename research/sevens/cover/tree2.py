"""Two-level certificate search, class 4|n, pure 2-power centres h = 2^e H, e=0..4.

Geometry: X_i = f_i + (Omega_i mod 32) in [0,32), i in {0:even, 1:odd+ (=1 mod 4), 2:odd- (=3 mod 4)};
  X_0 + X_+ + X_- = 32 g, g in {1,2}.   (from omega_0+omega_++omega_- = 0)
Digits:   Z_i = Omega_i >> 5, Z_0 + Z_+ + Z_- = -g (exact, 2-adic).
Candidate (e,F,i,k), d = 1 for i=0 else 0, D = 2^(e+d):
  W = (X_i mod D) + k D,   U = 2^d (k - (floor(X_i) >> (e+d)) - 2^(5-e-d) Z_i),
  m = Sc/3 - U p_i (mod 2^s),  p_i = (3 omega_i^2 - 1)/6  (omega_i low bits from ell = n mod 2^L).
Window certain-in: W_hi^3/6 <= tau_lo - g_F j^3 - EPS and W_lo^3/6 >= tau_hi - (g_F+lam) j^3 + EPS."""
from fractions import Fraction as Fr
from menu import Q, roots2
from rules import RULES, rule_status
from collections import Counter
EPS=Fr(1,2**40)
FORMS=[(1,1,1),(1,2,2),(1,1,2),(2,3,6)]
RL={F:[r for r in RULES if r[1]==F] for F in FORMS}
SMAX=12

# ---------- geometry ----------
def Xint(G,i):
    if i<2: return G['X'][i]
    lo=32*G['g']-G['X'][0][1]-G['X'][1][1]; hi=32*G['g']-G['X'][0][0]-G['X'][1][0]
    return (lo,hi)
def avail(G):
    """candidates certainly in window: list of (e,F,i,k,rule,I) with I = floor(X_i);  also count uncertain."""
    out=[]; unc=[]
    T1,T2=G['T']
    for i in range(3):
        xl,xh=Xint(G,i)
        if xl<0 or xh>32: return None,None
        I=int(xl)
        if xh>I+1: I=None      # integer part not fixed
        for e in range(5):
            d=1 if i==0 else 0; D=2**(e+d); j=2**e
            for F in FORMS:
                gF=Fr(sum(c**3 for c in F),3)
                if I is None:
                    unc.append(('I',i)); continue
                base=I%D
                for rule in RL[F]:
                    lam=rule[2]
                    k=0
                    while True:
                        Wl=xl-I+base+k*D; Wh=xh-I+base+k*D
                        if Wl**3/6>T2-gF*j**3+EPS: break
                        if Wh**3/6>=T1-(gF+lam)*j**3-EPS:
                            inn=(Wh**3/6<=T1-gF*j**3-EPS) and (Wl**3/6>=T2-(gF+lam)*j**3+EPS)
                            if inn: out.append((e,F,i,k,rule,I))
                            else: unc.append(('W',i,e,F,k,rule[0]))
                        k+=1
    return out,unc

# ---------- discrete ----------
INV3={}
def inv3(s):
    if s not in INV3: INV3[s]=pow(3,-1,2**s)
    return INV3[s]
RCACHE={}
def lowroots(ell,L):
    key=(ell,L)
    if key not in RCACHE:
        R=roots2(ell,L)
        w0=[x for x in R if x%2==0][0]
        wp=sorted(set(x%2**L for x in R if x%4==1)); wm=sorted(set(x%2**L for x in R if x%4==3))
        assert len(wp)==1 and len(wm)==1
        RCACHE[key]=(w0,wp[0],wm[0])
    return RCACHE[key]
def status(c,S,g):
    """('ok'|'dead'|('need',var))"""
    e,F,i,k,rule,I=c; name=rule[0]; d=1 if i==0 else 0
    (z0,n0),(zp,np_)=S['Z']
    if i==2: nz=min(n0,np_); zi=(-g-z0-zp)%(2**nz) if nz>0 else 0
    elif i==0: nz,zi=n0,z0
    else: nz,zi=np_,zp
    ell,L=S['ell']
    sh=5-e-d
    q_U=d+sh+nz            # U known mod 2^q_U
    if L<3: q_p=0
    else: q_p=(L+1) if i==0 else (L-1)
    s=min(q_U,q_p,SMAX)
    r3=None
    if name in ('B111','F236'):
        if S['a6'] is None: return ('need','a6')
        if S['n3'] is None: return ('need','n3')
        if i<2 and S['rho'][i] is None: return ('need',('rho',i))
        if i==2 and None in S['rho']: return ('need',('rho',S['rho'].index(None)))
        Hm=pow(2,S['a6'],9)
        cs=S['cs']
        if cs is None: return ('need','cs')
        ri=S['rho'][i] if i<2 else (cs*Hm-S['rho'][0]-S['rho'][1])%9
        D=2**(e+d)
        w9=(ri+Hm*((I%D)+k*D))%9
        h9=(Hm*pow(2,e,9))%9
        C3=sum((((c**3*h9**3-c*h9)%9)//3) for c in F)%3
        Qw=((w9**3-w9)//6)%3
        r3=((S['n3']-C3-Qw)*(h9%3))%3
        if r3==1: return ('dead',None)
    if s<=0:
        return ('need',('Z',i) if q_U<=q_p else 'ell')
    M=2**s
    Ival=I>>(e+d)
    Uv=(2**d*(k-Ival-2**sh*zi))%(2**(s+1))
    w0,wp,wm=lowroots(ell,L)
    Sc=sum(F)
    if i==0:
        m=(Sc*inv3(s)-(Uv//2)*((3*w0*w0-1)*inv3(s)))%M
    else:
        wi=wp if i==1 else wm
        p=((3*wi*wi-1)//2*inv3(s))%M
        m=(Sc*inv3(s)-Uv*p)%M
    st=rule_status(name,m,s,r3 if r3 is not None else 0)
    if st=='bad': return ('dead',None)
    if st=='def': return ('ok',None)
    if s>=SMAX: return ('dead',None)
    return ('need',('Z',i) if q_U<=q_p else 'ell')

def dsplit(S,var):
    if var=='a6': return [dict(S,a6=x) for x in range(6)]
    if var=='n3': return [dict(S,n3=x) for x in range(3)]
    if var=='ell':
        ell,L=S['ell']; return [dict(S,ell=(ell+b*2**L,L+1)) for b in (0,1)]
    if var[0]=='rho':
        out=[]
        for x in range(9):
            r=list(S['rho']); r[var[1]]=x; out.append(dict(S,rho=tuple(r)))
        return out
    if var[0]=='Z':
        i=var[1]
        if i==2: i=0 if S['Z'][0][1]<=S['Z'][1][1] else 1
        out=[]
        for b in (0,1):
            Z=list(S['Z']); v,n=Z[i]; Z[i]=(v+b*2**n,n+1); out.append(dict(S,Z=tuple(Z)))
        return out
DST={'nodes':0,'fail':0}
DFAILS=[]
COST={'a6':6,'n3':3,'ell':2}
def dsolve(cs_list,S,g,depth=0):
    """discrete solve for a list of available candidates; returns tree"""
    DST['nodes']+=1
    needs=Counter(); live=[]
    for c in cs_list:
        st=status(c,S,g)
        if st[0]=='ok': return ('leaf',c)
        if st[0]=='need': live.append(c); needs[st[1] if not (isinstance(st[1],tuple) and st[1][0]=='Z' and st[1][1]==2) else ('Z',0 if S['Z'][0][1]<=S['Z'][1][1] else 1)]+=1
    if not live or depth>60:
        DST['fail']+=1; DFAILS.append((S,g)); return ('fail',S)
    # cheapest-per-candidate: prefer binary splits; 3-adic only when nothing binary remains
    def cost(v):
        if isinstance(v,tuple) and v[0]=='rho': return 9
        return COST.get(v,2) if not isinstance(v,tuple) else 2
    var=max(needs.items(),key=lambda kv:(kv[1]/cost(kv[0])))[0]
    kids=dsplit(S,var)
    return ('split',var,[dsolve(live,K,g,depth+1) for K in kids])
def dsize(t):
    if t[0]!='split': return 1
    return 1+sum(dsize(x) for x in t[2])
