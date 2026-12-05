"""Residue masks for a general modulus 3^r (27: base menu, 81: extended menu with 9H and half centres).
Global data: nn = n mod 3^(r-1), aa = a mod 2*3^(r-1)."""
from functools import lru_cache
from masks2 import two_adic, _pos
from tree3 import tetmod
@lru_cache(maxsize=None)
def three_mask(c,nn,aa,MOD):
    e,f,F,i,k,rule,I,beta=c; name=rule[0]; Sc=sum(F)
    posn,posd=_pos(c)
    mask=0
    def H(M): return pow(2,aa,M)
    def POS(M): return (posn*pow(posd,-1,M))%M
    for rho in range(MOD):
        ok=True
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
def rot(m,s,MOD):
    s%=MOD; full=(1<<MOD)-1
    return ((m<<s)|(m>>(MOD-s)))&full
def sumset_hit(B0,B1,B2,target,MOD):
    S=0
    b=B0
    while b:
        low=b&-b; b0=low.bit_length()-1; b^=low
        S|=rot(B1,b0,MOD)
    # need b2 in B2 with target-b2 in S  <=>  rot(S, -target) & neg(B2)
    for b2 in range(MOD):
        if (B2>>b2)&1 and (S>>((target-b2)%MOD))&1:
            # recover a triple for diagnosis
            t=(target-b2)%MOD
            for b0 in range(MOD):
                if (B0>>b0)&1 and (B1>>((t-b0)%MOD))&1: return (b0,(t-b0)%MOD,b2)
    return None
def mask_leaf(cands,S,g,cs,MOD):
    full=(1<<MOD)-1
    ok2=[c for c in cands if two_adic(c,S,g)[0]=='ok']
    if not ok2: return ('no2adic',)
    q=MOD//3; period=2*q
    for aa in range(period):
        Hm=pow(2,aa,MOD)
        for nn in range(q):
            OK=[0,0,0]
            for c in ok2: OK[c[3]]|=three_mask(c,nn,aa,MOD)
            bad=sumset_hit(full&~OK[0],full&~OK[1],full&~OK[2],(cs*Hm)%MOD,MOD)
            if bad is not None: return (nn,aa,bad)
    return None
