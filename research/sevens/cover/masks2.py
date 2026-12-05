"""Fast residue masks: status(c,S) == 'ok'  <=>  three_ok(c, rho_i, nn, aa) and two_adic(c,S) == 'ok'.
three_ok is the 3-adic block of tree3.status with root i's residue given directly (mod 27);
two_adic is its 2-adic tail (copied verbatim).  Cross-checked against tree3.status in check_masks2()."""
from functools import lru_cache
from tree3 import lowroots, inv3, SMAX, tetmod
from rules import rule_status
MOD=27
def _pos(c):
    e,f,F,i,k,rule,I,beta=c; d=1 if i==0 else 0; ed=e+d
    if ed>=0: return ((I%(2**ed))+k*2**ed),1
    return (k-beta),2**(-ed)
@lru_cache(maxsize=None)
def three_mask(c,nn,aa):
    """bitmask over rho in Z/27 of 3-adic acceptability of candidate c (nn = n mod 9, aa = a mod 18)."""
    e,f,F,i,k,rule,I,beta=c; name=rule[0]; Sc=sum(F)
    posn,posd=_pos(c)
    mask=0
    for rho in range(MOD):
        ok=True
        def H(M): return pow(2,aa,M)
        def POS(M): return (posn*pow(posd,-1,M))%M
        if f>=1:
            M=3**f
            wM=(rho+H(3*M)*POS(3*M))%(3*M)
            b3=(H(3)*pow(2,e,3))%3
            if (tetmod(wM,M)-(nn+3**(f-1)*b3*Sc))%M!=0: ok=False
        if ok and name in ('B111','F236'):
            if f==0:
                w9=(rho+H(9)*POS(9))%9
                h9=(H(9)*pow(2,e,9))%9
                C3=sum((((cc**3*h9**3-cc*h9)%9)//3) for cc in F)%3
                r3=((nn%3-C3-tetmod(w9,3))*(h9%3))%3
            else:
                M1=3**(f+1)
                wM=(rho+H(3*M1)*POS(3*M1))%(3*M1)
                bb=(H(9)*pow(2,e,9))%9
                num=(nn%M1+3**(f-1)*bb*Sc-tetmod(wM,M1))%M1
                r3=((num//3**f)*(bb%3))%3
            if r3==1: ok=False
        if ok: mask|=1<<rho
    return mask
def two_adic(c,S,g):
    e,f,F,i,k,rule,I,beta=c; name=rule[0]; d=1 if i==0 else 0
    ed=e+d
    (z0,n0),(zp,np_)=S['Z']
    if i==2: nz=min(n0,np_); zi=(-g-z0-zp)%(2**nz) if nz>0 else 0
    elif i==0: nz,zi=n0,z0
    else: nz,zi=np_,zp
    ell,L=S['ell']; sh=5-e-d
    Sc=sum(F)
    Ival=(I>>ed) if ed>=0 else I*2**(-ed)+beta
    q_U=sh+nz
    q_p=0 if L<3 else ((L+1) if i==0 else (L-1))
    s=min(q_U,q_p,SMAX)
    if s<=0: return ('need',('Z',i) if q_U<=q_p else 'ell')
    M2=2**s
    Uv=(2**d*(k-Ival-2**sh*zi))%(2**(s+1))
    w0,wp,wm=lowroots(ell,L)
    if i==0: X=(Uv//2)*(3*w0*w0-1)
    else:
        wi=wp if i==1 else wm; X=Uv*((3*wi*wi-1)//2)
    m=((3**f*Sc-X)*pow(inv3(s),f+1,M2))%M2
    st=rule_status(name,m,s,0)
    if st=='bad': return ('dead',None)
    if st=='def': return ('ok',None)
    if s>=SMAX: return ('dead',None)
    return ('need',('Z',i) if q_U<=q_p else 'ell')
FULL=(1<<MOD)-1
def sumset_target(B0,B1,B2,target):
    """is there b0+b1+b2 = target (mod 27) with bi in Bi (bitmasks)?  returns triple or None"""
    for b0 in range(MOD):
        if not (B0>>b0)&1: continue
        for b1 in range(MOD):
            if not (B1>>b1)&1: continue
            b2=(target-b0-b1)%MOD
            if (B2>>b2)&1: return (b0,b1,b2)
    return None
def mask_leaf(cands,S,g,cs):
    ok2=[c for c in cands if two_adic(c,S,g)[0]=='ok']
    for aa in range(18):
        Hm=pow(2,aa,MOD)
        for nn in range(9):
            OK=[0,0,0]
            for c in ok2: OK[c[3]]|=three_mask(c,nn,aa)
            B=[FULL&~x for x in OK]
            bad=sumset_target(B[0],B[1],B[2],(cs*Hm)%MOD)
            if bad is not None: return (nn,aa,bad,[bin(b).count('1') for b in B])
    return None
def check_masks2(trials=3000,seed=1):
    import random
    from fractions import Fraction as Fr
    import geo3
    from validate3 import point
    from tree3 import status
    from masks import three_adic_state
    rng=random.Random(seed); bad=0; tot=0
    a=30; H=2**a
    for _ in range(trials//30):
        n=rng.randrange(935*H**3,937*H**3); n-=n%4
        G,S,ws=point(n,a)
        A=geo3.avail3(G)
        for t in range(30):
            n0=rng.randrange(0,5); n1=rng.randrange(0,5); L=rng.randrange(2,9)
            S2=dict(S,Z=((S['Z'][0][0]%2**n0,n0),(S['Z'][1][0]%2**n1,n1)),ell=(n%2**L,L))
            c=rng.choice(A); i=c[3]
            nn=rng.randrange(9); aa=rng.randrange(18); rho=rng.randrange(27)
            full=status(c,three_adic_state(S2,i,rho,nn,aa,G['cs']),G['g'],G['cs'])[0]=='ok'
            fast=((three_mask(c,nn,aa)>>rho)&1)==1 and two_adic(c,S2,G['g'])[0]=='ok'
            tot+=1
            if full!=fast: bad+=1
    return tot,bad
if __name__=='__main__':
    print('cross-check status == three_ok & two_adic:',check_masks2())
