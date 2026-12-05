"""Six-term construction: centres h-b, h, h+b; offsets u-d, y, u+d.
 r = 6Q(h) + h[2b^2+2u^2+2d^2+y^2] + 4bud."""
from math import isqrt
def Q(t): return (t**3-t)//6
def centred_u(r,h,b,d):
    q=h//4
    u=((r//4)*pow(b*d,-1,q))%q
    if u>q//2: u-=q
    return u
def Yval(r,h,b,d,u):
    num=r-6*Q(h)-4*b*u*d
    assert num%h==0
    return num//h-2*(b*b+u*u+d*d)
def indices(h,b,d,u,y):
    return [h-b+(u-d),h-b-(u-d),h+y,h-y,h+b+(u+d),h+b-(u+d)]
def check_witness(r,h,b,d,u,y):
    idx=indices(h,b,d,u,y)
    assert all(t>=0 for t in idx)
    return sum(Q(t) for t in idx)==r, idx
def search(r,h,lifts=(0,),bmax=None):
    """all odd b,d <= bmax (default h/16); centred u plus lifts j*h/4 within the offset bounds."""
    bmax=bmax or h//16; q=h//4
    Ys=set(); sq=[]
    for b in range(1,bmax+1,2):
        for d in range(1,bmax+1,2):
            u0=centred_u(r,h,b,d)
            for j in lifts:
                u=u0+j*q
                if abs(u-d)>h-b or abs(u+d)>h+b: continue
                Y=Yval(r,h,b,d,u)
                if Y<0: continue
                Ys.add(Y)
                s=isqrt(Y)
                if s*s==Y and s<=h: sq.append((b,d,u,s))
    return Ys,sq
if __name__=='__main__':
    a=10; H=2**a; h=8*H
    r=1003948605524
    print('r/H^3 =',r/H**3,' 4|r:',r%4==0)
    b,d,u,y=121,171,631,7386
    print('centred u for (121,171):',centred_u(r,h,b,d))
    ok,idx=check_witness(r,h,b,d,u,y); print('regression witness sums to r:',ok,idx)
    print('Y =',Yval(r,h,b,d,u),'y^2 =',y*y)
    for rr in (1003948605524,1003948606228):
        Ys,sq=search(rr,h)
        print(f'r={rr}: centred-u full search (odd b,d<=h/16): distinct Y {len(Ys)}, square hits {len(sq)}', sq[:3])
