"""Independent replay of a certificate tree (no code shared with the search except Q/roots2 helpers).

Spec of what the tree proves (class 4 | n, a >= 26, H = 2^a, tau = n/H^3 in [T1,T2]):
  every state (g, cs, I0, I+, f0, f+, tau, Z0, Z+, ell, n mod 27, a mod 54, rho0, rho+) lies in some leaf,
  and the leaf's candidate (e,f,F,i,k,rule) is window-certain on the leaf box and its residue status is 'def'.
Checks performed here:
  * root cells: all (g,cs,I0,I+) with 0 <= I- = 32g-cs-I0-I+ <= 31, g,cs in {1,2}, full f-boxes;
  * every 'd' node's children are exactly the refinements of its variable; every 'g' node bisects the
    dimension chosen by the documented rule; 'empty' boxes really are empty;
  * every leaf: window certainty (exact rationals) and residue status (independent integer computation).
"""
from fractions import Fraction as Fr
import sys, pickle
sys.setrecursionlimit(100000)
from menu import roots2

EPS=Fr(1,2**40)
RULES={'A111':((1,1,1),Fr(1)),'B111':((1,1,1),Fr(6,5)),'A122':((1,2,2),Fr(1)),'L122a':((1,2,2),Fr(3)),
       'A112':((1,1,2),Fr(1)),'L112':((1,1,2),Fr(3,2)),'F236':((2,3,6),Fr(8))}
MIN=Fr(1,2**12)

def good3(r,s):            # 'def' for NotExc m from m mod 2^s  (independent re-implementation)
    while True:
        if s<2: return False
        if r%4==0:
            if r%(2**s)==0: return False
            r//=4; s-=2; continue
        if r%4 in (1,2): return True
        return s>=3 and r%8!=7
def good112(r,s):
    while True:
        if s<2: return False
        if r%4==0:
            if r%(2**s)==0: return False
            r//=4; s-=2; continue
        if r%4 in (1,3): return True
        return (s>=4 and r%16!=14) or (s>=3 and r%8==2)

def fm_box(G):
    (a0,b0),(ap,bp)=G['f']; cs=G['cs']
    lo=max(Fr(0),cs-b0-bp); hi=min(Fr(1),cs-a0-ap)
    if lo>hi or hi<=0 or lo>=1: return None
    return (lo,hi)
def window_ok(G,e,f,F,i,k,rule):
    fb=G['f'][i] if i<2 else fm_box(G)
    if fb is None: return False
    fl,fh=fb; I=G['I'][i]; d=1 if i==0 else 0; ed=e+d
    if ed>=0: D=Fr(2)**ed; base=I%(2**ed); off=0
    else:
        D=Fr(1,2)
        if fh<=Fr(1,2): off=0
        elif fl>=Fr(1,2): off=Fr(1,2)
        else: return False
        base=0
    Wl=fl-off+base+k*D; Wh=fh-off+base+k*D
    if Wl<0: return False
    j=Fr(2)**e*3**f; g=Fr(sum(c**3 for c in F),3); lam=RULES[rule][1]
    T1,T2=G['T']
    return Wh**3/6<=T1-g*j**3-EPS and Wl**3/6>=T2-(g+lam)*j**3+EPS

def residues_ok(G,S,e,f,F,i,k,rule):
    g=G['g']; cs=G['cs']; I=G['I'][i]; d=1 if i==0 else 0; ed=e+d
    fb=G['f'][i] if i<2 else fm_box(G)
    beta=0
    if ed<0: beta=0 if fb[1]<=Fr(1,2) else 1
    # 2-adic: U = 2^d (k - Ival - 2^(5-ed) Z_i)
    (z0,n0),(zp,np_)=S['Z']
    if i==0: Z,nz=z0,n0
    elif i==1: Z,nz=zp,np_
    else: nz=min(n0,np_); Z=(-g-z0-zp)%(2**nz)
    Ival=(I>>ed) if ed>=0 else 2*I+beta
    sh=5-ed
    ell,L=S['ell']
    if L<3: return False
    R=roots2(ell,L)
    if i==0: cand=[x for x in R if x%2==0]; q=L+1
    else:
        cand=sorted(set(x%2**L for x in R if x%4==(1 if i==1 else 3))); q=L
    sU=sh+nz; sP=q if i==0 else q-1      # m known mod 2^(sh+nz) (U/2^d known mod 2^(sh+nz))
    s=min(sU,sP,12)
    if s<1: return False
    Sc=sum(F); M=2**s
    name=rule
    for om in cand:
        U=(2**d*(k-Ival-2**sh*Z))
        X=(U*(3*om*om-1))//2       # exact: U even (i=0) or 3om^2-1 even (odd root)
        num=(3**f*Sc-X)%M
        m=(num*pow(3**(f+1),-1,M))%M
        # rule residue predicates
        if name in ('A112','L112'):
            if not good112(m,s): return False
            if name=='L112' and m%2!=0: return False
        else:
            if not good3(m,s): return False
            if name=='L122a' and (s<2 or m%4 not in (0,3)): return False
    # 3-adic admissibility and m mod 3
    need3 = f>=1 or name in ('B111','F236')
    if need3:
        if S['aa'][1]<0: return False
        a_v,a_k=S['aa']; amod=2*3**a_k
        # 2^a mod 3^r known iff 3^r | ... order of 2 mod 3^r is 2*3^(r-1) divides amod
        def two_a(Mod):
            r=0; t=Mod
            while t>1: t//=3; r+=1
            if 2*3**(r-1)>amod or amod%(2*3**(r-1)): return None
            return pow(2,a_v,Mod)
        def rho(j,Mod):
            v,r=S['rho'][j]
            if 3**r<Mod or (3**r)%Mod: return None
            return v%Mod
        def rho_i(Mod):
            if i<2: return rho(i,Mod)
            r0=rho(0,Mod); r1=rho(1,Mod); h=two_a(Mod)
            if None in (r0,r1,h): return None
            return (cs*h-r0-r1)%Mod
        def wmod(Mod):
            r=rho_i(Mod); h=two_a(Mod)
            if r is None or h is None: return None
            if ed>=0: pos=((I%(2**ed))+k*2**ed)%Mod
            else: pos=((k-beta)*pow(2,-1,Mod))%Mod
            return (r+h*pos)%Mod
        nv,nq=S['nn']
        def nmod(Mod):
            if 3**nq<Mod: return None
            return nv%Mod
        tet=lambda w,Mod: ((w**3-w)//6)%Mod
        if f>=1:
            Mf=3**f; w=wmod(3*Mf); nn=nmod(Mf); h3=two_a(3)
            if None in (w,nn,h3): return False
            b3=(h3*pow(2,e,3))%3
            if (tet(w,Mf)-nn-3**(f-1)*b3*Sc)%Mf: return False
        if name in ('B111','F236'):
            if f==0:
                w=wmod(9); nn=nmod(3); h9=two_a(9)
                if None in (w,nn,h9): return False
                hh=(h9*pow(2,e,9))%9
                C3=sum((((c**3*hh**3-c*hh)%9)//3) for c in F)%3
                r3=((nn-C3-tet(w,3))*(hh%3))%3
            else:
                M1=3**(f+1); w=wmod(3*M1); nn=nmod(M1); h9=two_a(9)
                if None in (w,nn,h9): return False
                bb=(h9*pow(2,e,9))%9
                numr=(nn+3**(f-1)*bb*Sc-tet(w,M1))%M1
                if numr%(3**f): return False
                r3=((numr//3**f)*(bb%3))%3
            if r3==1: return False
    return True

def refine(S,var):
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
        i=var[1]; out=[]
        for b in (0,1):
            Z=list(S['Z']); v,n=Z[i]; Z[i]=(v+b*2**n,n+1); out.append(dict(S,Z=tuple(Z)))
        return out
    raise ValueError(var)
def bisect(G):
    wT=(G['T'][1]-G['T'][0])/16; (a0,b0),(ap,bp)=G['f']; w0=b0-a0; w1=bp-ap
    if max(wT,w0,w1)<MIN: return None
    if wT>=max(w0,w1):
        a,b=G['T']; c=(a+b)/2; return [dict(G,T=(a,c)),dict(G,T=(c,b))]
    i=0 if w0>=w1 else 1
    a,b=G['f'][i]; c=(a+b)/2
    f1=list(G['f']); f1[i]=(a,c); f2=list(G['f']); f2[i]=(c,b)
    return [dict(G,f=tuple(f1)),dict(G,f=tuple(f2))]
STAT={'leaves':0,'d':0,'g':0,'empty':0}
def check(t,G,S):
    kind=t[0]
    if kind=='leaf':
        e,f,F,i,k,rule,I,beta=t[1]
        assert I==G['I'][i]
        if not window_ok(G,e,f,F,i,k,rule): raise AssertionError(('window',t[1],G))
        if not residues_ok(G,S,e,f,F,i,k,rule): raise AssertionError(('residue',t[1],G,S))
        STAT['leaves']+=1; return
    if kind=='empty':
        assert fm_box(G) is None, ('nonempty',G); STAT['empty']+=1; return
    if kind=='tier':
        return check(t[2],G,S)
    if kind=='d':
        var=t[1]; kids=refine(S,var); assert len(kids)==len(t[2])
        STAT['d']+=1
        for K,c in zip(kids,t[2]): check(c,G,K)
        return
    if kind=='g':
        kids=bisect(G); assert kids is not None and len(kids)==len(t[1])
        STAT['g']+=1
        for K,c in zip(kids,t[1]): check(c,K,S)
        return
    raise AssertionError(('bad node',kind))
def root_state(): return dict(Z=((0,0),(0,0)),ell=(0,2),nn=(0,0),aa=(0,-1),rho=((0,0),(0,0)))
def all_cells(T1,T2):
    out=[]
    for g in (1,2):
        for cs in (1,2):
            for I0 in range(32):
                for Ip in range(32):
                    Im=32*g-cs-I0-Ip
                    if 0<=Im<=31: out.append(dict(T=(T1,T2),f=((Fr(0),Fr(1)),(Fr(0),Fr(1))),g=g,cs=cs,I=(I0,Ip,Im)))
    return out
if __name__=='__main__':
    T1,T2=Fr(sys.argv[1]),Fr(sys.argv[2])
    cells=all_cells(T1,T2)
    trees={}
    for fn in sys.argv[3:]:
        res,bad=pickle.load(open(fn,'rb'))
        assert not bad, bad
        for idx,t in res: trees[idx]=t
    assert sorted(trees)==list(range(len(cells))), 'missing cells'
    for idx,G in enumerate(cells):
        check(trees[idx],G,root_state())
    print('REPLAY OK', len(cells),'cells', STAT)
