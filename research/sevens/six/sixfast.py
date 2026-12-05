"""Vectorised six-term search: odd b,d <= h/16, centred u and lifts u+j*h/4 within offset bounds."""
import numpy as np
from math import isqrt
from sixcore import Q, centred_u, Yval
def inv_odd_mod2k(x,k):
    """inverses of odd int64 array x modulo 2^k (Newton)."""
    y=x.copy(); m=(1<<k)-1
    for _ in range(7): y=(y*(2-x*y))&m
    return y
def six_hits(r,h,lifts=(0,),limit=None):
    q=h//4; kq=q.bit_length()-1; bmax=h//16
    N0=r-6*Q(h); assert N0%1==0
    ds=np.arange(1,bmax+1,2,dtype=np.int64)
    r4=(r//4)%q
    hits=[]; nY=0
    for b in range(1,bmax+1,2):
        bd=(b*ds)%q
        u0=(r4*inv_odd_mod2k(bd,kq))&(q-1)
        u0=np.where(u0>q//2,u0-q,u0)
        for j in lifts:
            u=u0+j*q
            ok=(np.abs(u-ds)<=h-b)&(np.abs(u+ds)<=h+b)
            # Y = (N0 - 4 b u d)/h - 2(b^2+u^2+d^2)   (exact: h | N0 - 4bud)
            num=N0-4*b*u*ds
            Y=num//h-2*(b*b+u*u+ds*ds)
            Y=np.where(ok&(Y>=0),Y,-1)
            s=np.sqrt(np.maximum(Y,0).astype(np.float64)).astype(np.int64)
            for t in (s-1,s,s+1):
                m=(t*t==Y)&(Y>=0)&(t<=h)
                if m.any():
                    for idx in np.nonzero(m)[0]:
                        hits.append((b,int(ds[idx]),int(u[idx]),int(t[idx]),j))
                        if limit and len(hits)>=limit: return hits
    return hits
if __name__=='__main__':
    a=10; H=2**a; h=8*H
    for r in (1003948605524,1003948606228):
        print(r,'centred hits',six_hits(r,h)[:3],'with lifts',len(six_hits(r,h,lifts=(-3,-2,-1,0,1,2,3))))
