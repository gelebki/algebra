import random, sys
from math import gcd, isqrt
from sixcore import Q
from sixfast import six_hits
LIFTS=(-3,-2,-1,0,1,2,3)
def general_hits(r,h,limit=1,parity='odd'):
    """h = 0 mod 4, q = h/4, b,d <= h/16 with gcd(bd,q)=1 (parity 'odd') or any b,d coprime to q's odd part
    with true divisibility (parity 'any'): solve 4bud = r (mod h) for u in all classes, |u-d|<=h-b etc."""
    assert h%4==0; q=h//4; N0=r-6*Q(h); hits=[]
    for b in range(1,h//16+1):
        for d in range(1,h//16+1):
            if parity=='odd' and (b%2==0 or d%2==0): continue
            g=gcd(b*d,q)
            # need 4bud = N0 mod h  <=>  bud = N0/4 mod q  (N0 = r mod h, 4|r, 4|h)
            t=(N0//4)%q
            if t%g: continue
            qq=q//g; u0=((t//g)*pow((b*d)//g,-1,qq))%qq if qq>1 else 0
            for u in range(u0-4*q,u0+4*q+1,qq):
                if abs(u-d)>h-b or abs(u+d)>h+b: continue
                num=N0-4*b*u*d
                if num%h: continue
                Y=num//h-2*(b*b+u*u+d*d)
                if Y<0: continue
                s=isqrt(Y)
                if s*s==Y and s<=h:
                    hits.append((b,d,u,s));
                    if len(hits)>=limit: return hits
    return hits
a=int(sys.argv[1]); H=2**a; h=8*H; X=H**3; rng=random.Random(7); lo=935*X; hi=1873*X//2
zeros=[]
for _ in range(400):
    m=rng.randrange(lo//h+1,hi//h)
    if m%16!=11: continue
    r=m*h
    if not six_hits(r,h,lifts=LIFTS): zeros.append(r)
    if len(zeros)>=6: break
print(f'a={a}: zero-witness residuals (class r/h=11 mod 16, power-of-2 h, odd b,d, all lifts): {len(zeros)}')
for r in zeros:
    alt=[]
    for dh in (-8,-4,4,8,12,16):
        if general_hits(r,h+dh): alt.append(dh)
    ev=bool(general_hits(r,h,parity='any'))
    print(f'  r={r}: other h (h+dh) with witness: {alt};  same h with even b/d allowed: {ev}')
