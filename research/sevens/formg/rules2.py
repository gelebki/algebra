"""Repaired rule engine (exact integers throughout).
Raw frames: G and I themselves plus every frame of rules.json with a non-empty forced set (no filtering
by class certification).  Physical scale H (any positive integer, here mu*2^j), primitive centres c:
  r = R0 + H*m,  R0 = sum_i 2 Q(c_i H) = sum_i (c_i^3 H^3 - c_i H)/3 (exact),  0 <= m <= cmin^3 H^2.
EXACT mode: lam*m mod K_r forced and the actual Legendre target f*m not 4^e(8l+7).
CLASS mode (precision P): forced test mod K_r as before; Legendre test on the class of m modulo
K' = lcm(K_r, 2^P): certified iff every integer = f*(m mod K') (mod 2^{v2(f K')}) avoids 4^e(8l+7)."""
import json, sys
from math import gcd, isqrt
sys.path.insert(0,'../cover')
from menu import roots2
from rulecert import safe_class, exc, v2
def Q(x): return (x**3-x)//6
def icbrt(x):
    if x<=0: return 0
    y=int(round(x**(1/3)))
    while y**3>x: y-=1
    while (y+1)**3<=x: y+=1
    return y
def load_raw(path='rules.json'):
    raw=[dict(B=(1,1,5),c=(1,1,5),lam=1,K=1,forced={0}),dict(B=(1,1,1),c=(1,1,1),lam=1,K=1,forced={0})]
    for r in json.load(open(path)):
        raw.append(dict(B=tuple(r['B']),c=tuple(r['c']),lam=r['lam'],K=r['K'],forced=set(r['forced'])))
    for r in raw:
        r['f']=(5 if r['B']==(1,1,5) else 1)*r['lam']; r['cmin']=min(r['c'])
        r['name']=f"{r['B']}->{r['c']} lam{r['lam']} K{r['K']}"
    return raw
def R0(c,H): 
    t=sum(x**3*H**3-x*H for x in c); assert t%3==0; return t//3
def exact_ok(rule,H,r):
    d=r-R0(rule['c'],H)
    if d<0 or d%H: return None
    m=d//H
    if m>rule['cmin']**3*H*H: return None
    if (rule['lam']*m)%rule['K'] not in rule['forced']: return None
    if exc(rule['f']*m): return None
    return m
def class_ok(rule,H,r,P=6):
    m=exact_ok(rule,H,r)
    if m is None: return None
    Kp=rule['K']*(1<<P)//gcd(rule['K'],1<<P)
    return m if safe_class(rule['f']*(m%Kp), v2(rule['f']*Kp)) else None
_rc={}
def roots_mod2(c,e):
    key=(c,e)
    if key not in _rc: _rc[key]=roots2(c%(1<<e),e) if e>0 else [0,1]
    return _rc[key]
def witnesses(n,H,rules,mode='exact',P=6,first=True):
    """all (k, rule, m) with n - Q(k) certified at physical scale H. Candidate k: exact window range,
    2-adic root condition Q(k) = n - R0 (mod 2^{v2 H}), then exact divisibility by H."""
    e=v2(H); out=[]
    for rule in rules:
        R=R0(rule['c'],H); top=n-R
        if top<0: continue
        lo=top-rule['cmin']**3*H**3            # Q(k) in [lo, top]
        kmin=max(0,icbrt(6*max(lo,0))-2); kmax=icbrt(6*top)+2
        step=1<<(e+1)
        for r0 in roots_mod2(top% (1<<e) if e>0 else 0,e):
            k=r0+((kmin-r0)//step)*step
            if k<0: k+=step
            while k<=kmax:
                q=Q(k)
                if lo<=q<=top:
                    rr=n-q
                    m=exact_ok(rule,H,rr) if mode=='exact' else class_ok(rule,H,rr,P)
                    if m is not None:
                        out.append((k,rule['name'],m))
                        if first: return out
                k+=step
    return out
if __name__=='__main__':
    raw=load_raw()
    # regression 1 (identity core, (4,5,5), K=40)
    n=297205938224003816392771380627984632941902574991180367222906711216886803317
    g=2**80; H=27*g//128; k=12101851173433944134298282; m=292380719758657782610117756783766773510011254664
    assert n==Q(k)+(314*H**3-14*H)//3+H*m and (314*H**3-14*H)%3==0 and 0<=m<=64*H*H
    assert m%40==24 and m%16==8 and v2(m)==3
    rule=[r for r in raw if r['c']==(4,5,5)][0]
    from rulecert import build
    old=[x for x in build('rules.json',range(1,2)) if x['src']=='(1, 1, 1)(4, 5, 5)']
    print('old class table for (4,5,5):', 'absent (mcert empty)' if not old else old[0]['mcert'])
    assert exact_ok(rule,H,n-Q(k))==m, 'exact mode regression'
    assert class_ok(rule,H,n-Q(k),P=4)==m, 'class mode regression (precision mod 16)'
    print('regression 1 OK: exact and class(P=4) both accept; R0 =',R0(rule['c'],H)==(314*H**3-14*H)//3)
