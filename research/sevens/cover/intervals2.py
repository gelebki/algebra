"""Interval checker v2: sound residue classifier (classify.py), period computed from the actual menu with asserted
divisibilities, forms (1,1,1),(1,2,2),(1,1,2),(2,3,6).  Baseline intervals.py kept unchanged for comparison."""
from fractions import Fraction as Fr
from math import lcm
from menu import Q, icbrt, smooth3, roots2
from classify import classify
S_BITS=8
FORMS_ALL=[(1,1,1),(1,2,2),(1,1,2),(2,3,6)]
def centres(H,dmax):
    out=set()
    for d in range(dmax+1):
        for j in smooth3(16*2**d):
            if j%2==0 and d>0: continue
            out.add(Fr(j,2**d))
    return sorted(out)
def period(H,dmax,s=S_BITS):
    hs=[int(r*H) for r in centres(H,dmax)]
    for r,h in zip(centres(H,dmax),hs): assert r*H==h, "centre not integral at this H"
    L=1
    for h in hs: L=lcm(L,3*2**s*h)
    for h in hs: assert L%(3*2**s*h)==0
    return L,hs
def roots_mod_h(c,h):
    k=0;x=h
    while x%2==0: x//=2;k+=1
    f=0
    while x%3==0: x//=3;f+=1
    assert x==1
    R2=roots2(c%(2**k),k) if k>0 else [0,1]
    p2=2**(k+1); p3=3**(f+1)
    R3=[w for w in range(p3) if (Q(w)-c)%(3**f)==0]
    inv=pow(p2,-1,p3)
    return [a2+p2*(((a3-a2)*inv)%p3) for a2 in R2 for a3 in R3], p2*p3
def lam_and_status(F,m0,lemmas,s=S_BITS):
    """m0 = representative of m mod (3*2^s) (residues fixed by the class).  Returns (lambda, status) for the best
    certificate whose residue conditions hold; status from the sound classifier."""
    r2=m0%(2**s); r3=m0%3; r4=m0%4
    if F==(1,1,2):
        st=classify(r2,s,'s112'); lam=Fr(1)
        if 'L112' in lemmas and r2%2==0: lam=Fr(3,2)
        return lam,st
    st=classify(r2,s,'s3')
    if F==(1,1,1):
        lam=Fr(1)
        if 'B' in lemmas and r3!=1: lam=Fr(6,5)
        return lam,st
    if F==(1,2,2):
        lam=Fr(1)
        if 'L122' in lemmas:
            if r4 in (0,3): lam=Fr(3)
            elif r3!=1: lam=Fr(3,2)
        return lam,st
    if F==(2,3,6):
        if 'F236' not in lemmas or r3==1: return None,'bad'
        return Fr(8),st
def cover_class(nref,H,dmax,lemmas=('A','B','L122','L112','F236'),forms=FORMS_ALL,band=(512,4096)):
    L,hs=period(H,dmax)
    lo_band=band[0]*H**3; hi_band=band[1]*H**3-1
    defI=[]; posI=[]
    for h in hs:
        for F in forms:
            C=sum(2*Q(c*h) for c in F)
            R,per=roots_mod_h((nref-C)%h,h)
            wmax=icbrt(6*hi_band)+2
            for r0 in R:
                w=r0
                while w<=wmax:
                    P=Q(w)+C
                    if P>hi_band: break
                    if (nref-P)%h==0:
                        m0=(nref-P)//h
                        lam,st=lam_and_status(F,m0,lemmas)
                        if lam is not None and st!='bad':
                            top=P+h*int(lam*h*h)
                            I=(max(P,lo_band),min(top,hi_band))
                            if I[0]<=I[1]: (defI if st=='def' else posI).append(I)
                    w+=per
    def merge(Is):
        Is=sorted(Is); out=[]
        for x,y in Is:
            if out and x<=out[-1][1]+1: out[-1][1]=max(out[-1][1],y)
            else: out.append([x,y])
        return out
    return merge(defI), merge(defI+posI), L
def gaps(merged,nref,L,H,band=(512,4096)):
    lo_band=band[0]*H**3; hi_band=band[1]*H**3-1; out=[]; cur=lo_band
    for x,y in merged+[[hi_band+1,hi_band+1]]:
        if x>cur:
            first=cur+((nref-cur)%L)
            if first<=x-1: out.append((first/H**3,(x-1)/H**3,(x-1-first)//L+1))
        cur=max(cur,y+1)
    return out
