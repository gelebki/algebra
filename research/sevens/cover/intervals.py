"""Exact interval analysis for a fixed residue class b = n mod L, L = 2^(a+12)*3^5, in the band 512H^3 <= n < 4096H^3.
Certificates (lambda):  (1,1,1): A lam=1 [3sq];  B lam=6/5 [3sq, m%3!=1]
                        (1,2,2): A lam=1 [3sq];  L122 lam=3 [3sq, m%4 in {0,3}] / lam=3/2 [3sq, m%4 in {1,2}, m%3!=1]
                        (1,1,2): A lam=1 [rule 4^e(16l+14)]
Three-square status from m mod 2^8: 'def' (decided good), 'bad', or 'poss' (undecided: m = 0 mod 2^6 after stripping)."""
from fractions import Fraction as Fr
from menu import Q, icbrt, smooth3, FORMS
def sq_status(mres,s=8,rule='s3'):
    # mres = m mod 2^s; decide m not of form 4^e(8l+7) (or 4^e(16l+14) for rule s112)
    e=0; k=mres; mod=2**s
    while k%4==0 and mod>=64:
        if k==0: return 'poss'
        k//=4; mod//=4
    if rule=='s3': return 'bad' if k%8==7 else 'def'
    return 'bad' if k%16==14 else 'def'
def centres(H,dmax):
    out=set()
    for d in range(dmax+1):
        for j in smooth3(16*2**d):
            if j%2==0 and d>0: continue      # j even at depth d equals a shallower centre
            out.add((Fr(j,2**d)))
    return sorted(out)
def roots_mod_h(c,h):
    """all w mod period with Q(w) = c mod h; period = 2^(k+1) 3^(f+1) for h = 2^k 3^f"""
    k=0; x=h
    while x%2==0: x//=2; k+=1
    f=0
    while x%3==0: x//=3; f+=1
    assert x==1
    p2=2**(k+1); p3=3**(f+1)
    R2=[w for w in range(p2) if (Q(w)-c)%(2**k)==0] if k<=12 else None
    if R2 is None:   # lift
        from menu import roots2
        R2=roots2(c%(2**k),k)
    R3=[w for w in range(p3) if (Q(w)-c)%(3**f)==0]
    per=p2*p3; out=[]
    inv=pow(p2,-1,p3)
    for a2 in R2:
        for a3 in R3:
            w=a2+p2*(((a3-a2)*inv)%p3); out.append(w)
    return out,per
def cover_class(nref,H,dmax,lemmas=('A','B','L122'),verbose=False):
    """returns merged covered intervals (definite) and (possible) for n = nref mod L within the band, plus candidate log"""
    a=H.bit_length()-1; L=2**(a+12)*3**5; lo_band=512*H**3; hi_band=4096*H**3-1
    b=nref%L; defI=[]; posI=[]; log=[]
    for rr in centres(H,dmax):
        h=int(rr*H)
        for F in FORMS:
            C=sum(2*Q(c*h) for c in F); S3=sum(c**3 for c in F)
            R,per=roots_mod_h((b-C)%h,h) if True else None
            wmax=icbrt(6*hi_band)+2
            for r0 in R:
                w=r0
                while w<=wmax:
                    P=Q(w)+C
                    if P>hi_band: break
                    if (nref-P)%h: w+=per; continue
                    m0=(nref-P)//h; m8=m0%256; m3=m0%3; m4=m0%4
                    rule='s112' if F==(1,1,2) else 's3'
                    st=sq_status(m8,rule=rule)
                    if st!='bad':
                        lams=[Fr(1)]
                        if F==(1,1,1) and 'B' in lemmas and m3!=1: lams.append(Fr(6,5))
                        if F==(1,2,2) and 'L122' in lemmas:
                            if m4 in (0,3): lams.append(Fr(3))
                            elif m3!=1: lams.append(Fr(3,2))
                        if F==(1,1,2) and 'L112' in lemmas and m0%2==0: lams.append(Fr(3,2))
                        if F==(1,1,2) and 'O112' in lemmas and m0%2==1: lams.append(Fr(3,2))
                        lam=max(lams)
                        top=P+h*int(lam*h*h)
                        I=(max(P,lo_band),min(top,hi_band))
                        if I[0]<=I[1]:
                            (defI if st=='def' else posI).append(I)
                            log.append((float(rr),F,w,I,st,float(lam)))
                    w+=per
    def merge(Is):
        Is=sorted(Is); out=[]
        for x,y in Is:
            if out and x<=out[-1][1]+1: out[-1][1]=max(out[-1][1],y)
            else: out.append([x,y])
        return out
    return merge(defI), merge(defI+posI), log, L
def gaps(merged,nref,L,H):
    """uncovered progression points n = nref mod L in band: list of (t_lo,t_hi, count)"""
    lo_band=512*H**3; hi_band=4096*H**3-1; out=[]; cur=lo_band
    for x,y in merged+[[hi_band+1,hi_band+1]]:
        if x>cur:
            # progression points in [cur, x-1]
            first=cur+((nref-cur)%L)
            if first<=x-1:
                cnt=(x-1-first)//L+1
                out.append((first/H**3,(x-1)/H**3,cnt))
        cur=max(cur,y+1)
    return out
