"""For a full-menu miss n: every physical scale H with a usable window (H = mu*2^j, mu <= 32),
every raw frame, every k with Q(k) in the exact window.  First failing condition:
  DIV      odd part of H does not divide r - R0 (2-adic part already satisfied by construction)
  LOCAL    m not represented by diag(c) over some Z_p (p | 2*prod c): genuine gap for these centres
  NOTFORCED / EXC  m locally represented by diag(c) but the frame certificate does not apply:
           a missing representation theorem, not a gap in the centres."""
import sys
from collections import Counter
sys.path.insert(0,'../fixedforms'); _argv=sys.argv; sys.argv=[sys.argv[0]]
from ffanalyze import primes_of
import numpy as np
def local_ok(A,coef,p):
    """True/False: A represented by sum coef_i x_i^2 mod p^k (k = v_p(A)+v_p(prod)+(4|2)); None if p^k > 2^20."""
    def val(n):
        k=0
        while n and n%p==0: n//=p; k+=1
        return k
    pr=1
    for x in coef: pr*=x
    k=val(A)+val(pr)+(4 if p==2 else 2); m=p**k
    if m>(1<<20): return None
    A%=m
    x=np.arange(m,dtype=np.int64); S=np.unique(x*x%m)
    ind=[np.zeros(m) for _ in coef]
    for i,c in enumerate(coef): ind[i][np.unique(c*S%m)]=1
    f=np.fft.rfft(ind[0])*np.fft.rfft(ind[1])*np.fft.rfft(ind[2])
    conv=np.fft.irfft(f,n=m)
    return bool(conv[A]>0.5)
from rules2 import load_raw, R0, Q, icbrt, exc, roots_mod2, v2
sys.argv=_argv
raw=load_raw()
def scales(n):
    hi=max(sum(x**3 for x in r['c'])/3+r['cmin']**3 for r in raw)
    lo_p=min(sum(x**3 for x in r['c'])/3 for r in raw)
    Hs=set()
    Hmax=icbrt(int(n/lo_p))+1; Hmin=icbrt(int(n/hi))
    j=0
    while 2**j<=Hmax:
        for mu in range(1,33):
            H=mu*2**j
            if Hmin<=H<=Hmax: Hs.add(H)
        j+=1
    return sorted(Hs)
def analyse(n):
    C=Counter(); ex=[]
    Hs=scales(n)
    for H in Hs:
        for rule in raw:
            R=R0(rule['c'],H); top=n-R
            if top<0: continue
            lo=top-rule['cmin']**3*H**3
            kmin=max(0,icbrt(6*max(lo,0))-2); kmax=icbrt(6*top)+2
            e=v2(H); step=1<<(e+1); ks=[]
            for r0 in roots_mod2(top%(1<<e),e):
                k=r0+((kmin-r0)//step)*step
                while k<=kmax:
                    if k>=0: ks.append(k)
                    k+=step
            for k in ks:
                q=Q(k)
                if not (lo<=q<=top): continue
                d=top-q
                if d%H: C['DIV']+=1; continue
                m=d//H; c=rule['c']
                res={p:local_ok(m,c,p) for p in sorted({2}|{p for x in c for p in primes_of(x)})}
                if any(v is False for v in res.values()): C['LOCAL']+=1; continue
                if any(v is None for v in res.values()): C['LOCAL-UNDETERMINED']+=1; continue
                if (rule['lam']*m)%rule['K'] not in rule['forced']: C['NOTFORCED(local ok)']+=1; ex.append((H,k,c,'NF')); continue
                if exc(rule['f']*m): C['EXC(local ok)']+=1; ex.append((H,k,c,'EXC')); continue
                C['OK']+=1
    return len(Hs),C,ex
for n in map(int,sys.argv[1:]):
    nh,C,ex=analyse(n)
    print('n =',n,' physical scales with a window:',nh)
    print('   first failing condition counts:',dict(C))
    print('   e.g. missing-theorem cases (H,k,c):',ex[:4],flush=True)
