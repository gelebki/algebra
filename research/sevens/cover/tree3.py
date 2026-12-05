"""Two-level model with centres h = 2^e 3^f H, e in 0..4, f in {0,1}.  (see tree2.py for the 2-adic part)
3-adic discrete state (lazy, 3-way refinements):
  rho_i = (omega_i mod H) mod 3^r  (i=0,1; rho_- = cs*H - rho_0 - rho_+),  r <= 3;
  nn = n mod 3^q, q <= 2;  aa = a mod (2*3^k)  (k <= 2, a parity first).
f=1 candidate (h = 3*2^e*H): admissible iff tet(w) = n + 2^(a+e) Sc (mod 3)  [w mod 9];
  18 m = 6 Sc - U (3 omega^2 - 1) (mod 2^t);   m mod 3 from (n - C - tet w) mod 9, C = -2^(a+e) Sc (mod 9).
f=0 candidate, m mod 3 = (n - C - tet w) * h (mod 3),  C mod 3 from h mod 9."""
from fractions import Fraction as Fr
from menu import Q, roots2
from rules import RULES, rule_status
from collections import Counter
import tree2
from tree2 import lowroots, inv3, SMAX, EPS
FORMS=[(1,1,1),(1,2,2),(1,1,2),(2,3,6)]
RL={F:[r for r in RULES if r[1]==F] for F in FORMS}
CENTRES=[(e,f) for f in (0,1) for e in range(5)]
def Hmod(S,M):
    """2^a mod M if determined by S['aa'], else None.  M in {3,9,27}"""
    v,k=S['aa']    # a mod (2*3^k) known as v, k=-1 means unknown
    need={3:0,9:1,27:2}[M]
    if k<need: return None
    return pow(2,v,M)
def rho(S,i,M,cs):
    r={3:1,9:2,27:3}[M]
    if i<2:
        v,ri=S['rho'][i]
        return v%M if ri>=r else None
    a0=rho(S,0,M,cs); a1=rho(S,1,M,cs); h=Hmod(S,M)
    if None in (a0,a1,h): return None
    return (cs*h-a0-a1)%M
def tetmod(w,M):   # tet(w) mod M from w mod 3M (M power of 3)
    return ((w**3-w)//6)%M
def need3(S,i,M,cs):
    """which 3-adic variable to refine to know rho_i mod M and 2^a mod M"""
    r={3:1,9:2,27:3}[M]; need={3:0,9:1,27:2}[M]
    if S['aa'][1]<need: return 'aa'
    for j in ([i] if i<2 else [0,1]):
        if S['rho'][j][1]<r: return ('rho',j)
    return None
def status(c,S,g,cs):
    e,f,F,i,k,rule,I=c; name=rule[0]; d=1 if i==0 else 0; D=2**(e+d)
    (z0,n0),(zp,np_)=S['Z']
    if i==2: nz=min(n0,np_); zi=(-g-z0-zp)%(2**nz) if nz>0 else 0
    elif i==0: nz,zi=n0,z0
    else: nz,zi=np_,zp
    ell,L=S['ell']; sh=5-e-d
    Sc=sum(F)
    pos=(I%D)+k*D
    # 3-adic admissibility (f=1)
    if f==1:
        nd=need3(S,i,9,cs)
        if nd: return ('need',nd)
        if S['nn'][1]<1: return ('need','nn')
        w9=(rho(S,i,9,cs)+Hmod(S,9)*pos)%9
        if (tetmod(w9,3)-(S['nn'][0]+Hmod(S,3)*pow(2,e,3)*Sc))%3!=0: return ('dead',None)
    # m mod 3 when the rule needs it
    r3=None
    if name in ('B111','F236'):
        M=3 if f==0 else 9
        nd=need3(S,i,3*M,cs)
        if nd: return ('need',nd)
        if S['nn'][1]<(1 if f==0 else 2): return ('need','nn')
        wM=(rho(S,i,3*M,cs)+Hmod(S,3*M)*pos)%(3*M)
        hb=(Hmod(S,M)*pow(2,e,M))%M          # 2^(a+e) mod M
        if f==0:
            h9=(Hmod(S,9)*pow(2,e,9))%9
            C3=sum((((c**3*h9**3-c*h9)%9)//3) for c in F)%3
            r3=((S['nn'][0]-C3-tetmod(wM,3))*(h9%3))%3
        else:
            # C = 9 S3 2^(3b) - Sc 2^b = -Sc 2^b (mod 9);  m = (n - C - tet w)/(3 2^b)
            num=(S['nn'][0]%9+Sc*hb-tetmod(wM,9))%9
            assert num%3==0
            r3=((num//3)*(hb%3))%3
        if r3==1: return ('dead',None)
    q_U=d+sh+nz
    q_p=0 if L<3 else ((L+1) if i==0 else (L-1))
    s=min(q_U,q_p,SMAX)
    if s<=0: return ('need',('Z',i) if q_U<=q_p else 'ell')
    M2=2**s
    Uv=(2**d*(k-(I>>(e+d))-2**sh*zi))%(2**(s+1))
    w0,wp,wm=lowroots(ell,L)
    if i==0: t=(Uv//2)*((3*w0*w0-1)*inv3(s))      # = U(3w^2-1)/6 ... handled below
    if i==0: X=(Uv//2)*(3*w0*w0-1)                # U(3w^2-1)/2
    else:
        wi=wp if i==1 else wm; X=Uv*((3*wi*wi-1)//2)
    # f=0: 3m = Sc - X ; f=1: 9m = 3Sc - X   (mod 2^s)
    if f==0: m=((Sc-X)*inv3(s))%M2
    else: m=((3*Sc-X)*inv3(s)*inv3(s))%M2
    st=rule_status(name,m,s,r3 if r3 is not None else 0)
    if st=='bad': return ('dead',None)
    if st=='def': return ('ok',None)
    if s>=SMAX: return ('dead',None)
    return ('need',('Z',i) if q_U<=q_p else 'ell')
def dsplit(S,var):
    if var=='ell':
        ell,L=S['ell']; return [dict(S,ell=(ell+b*2**L,L+1)) for b in (0,1)]
    if var=='nn':
        v,q=S['nn']; return [dict(S,nn=(v+x*3**q,q+1)) for x in range(3)]
    if var=='aa':
        v,k=S['aa']
        if k<0: return [dict(S,aa=(x,0)) for x in range(2)]
        mod=2*3**k; return [dict(S,aa=(v+x*mod,k+1)) for x in range(3)]
    if var[0]=='rho':
        i=var[1]; v,r=S['rho'][i]; out=[]
        for x in range(3):
            R=list(S['rho']); R[i]=(v+x*3**r,r+1); out.append(dict(S,rho=tuple(R)))
        return out
    if var[0]=='Z':
        i=var[1]
        if i==2: i=0 if S['Z'][0][1]<=S['Z'][1][1] else 1
        out=[]
        for b in (0,1):
            Z=list(S['Z']); v,n=Z[i]; Z[i]=(v+b*2**n,n+1); out.append(dict(S,Z=tuple(Z)))
        return out
DST={'nodes':0,'fail':0}
class Budget(Exception): pass
BUD=[10**18]
def dsolve(cl,S,g,cs,depth=0):
    DST['nodes']+=1
    if DST['nodes']>BUD[0]: raise Budget
    needs=Counter(); live=[]
    for c in cl:
        st=status(c,S,g,cs)
        if st[0]=='ok': return ('leaf',c)
        if st[0]=='need':
            v=st[1]
            if isinstance(v,tuple) and v[0]=='Z' and v[1]==2: v=('Z',0 if S['Z'][0][1]<=S['Z'][1][1] else 1)
            live.append(c); needs[v]+=1
    if not live or depth>70:
        DST['fail']+=1; return ('fail',S)
    var=max(needs.items(),key=lambda kv:(kv[1]/(3 if kv[0] in ('nn','aa') or (isinstance(kv[0],tuple) and kv[0][0]=='rho') else 2)))[0]
    return ('split',var,[dsolve(live,K,g,cs,depth+1) for K in dsplit(S,var)])
def root_state():
    return dict(Z=((0,0),(0,0)),ell=(0,2),nn=(0,0),aa=(0,-1),rho=((0,0),(0,0)))
