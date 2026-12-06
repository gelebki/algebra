# Mixed-centre test on REPORT5 survivors: h = 5D, b = beta*D/4, signed u, d.
# r = n - Q(k) = 6Q(h) + h(2b^2+2u^2+2d^2+y^2) + 4bud  (six_of_witness), with
# |u-d| <= h-b, |u+d| <= h+b, y <= h.  Mod 5 this needs 4bud == n - Q(k), never n == Q(k).
import sys, random, math
sys.path.insert(0,'../complement'); sys.path.insert(0,'../seventh')
from pilot import find_t
from sel3 import Q, exc
def blind(n,D,i):
    u=find_t(n,D,i)
    return all(((n-Q(2*(u+j*D)))//D)%3!=1 for j in range(3))
def eqfail(n,H,E):
    v=find_t(n,E,(E.bit_length()-1))
    for j in range(48):
        k=2*(v+j*E); q=Q(k)
        if k>=6*E*16 or q>n or (n-q)%H: continue
        m=(n-q)//H-H*H+1
        if 0<=m<=H*H and not exc(m): return False
    return True
def survivor(n,D,i):
    return n%5 in (2,3) and blind(n,D,i) and eqfail(n,81*(D//16),D//16) and eqfail(n,5*D,D//16)
def mixed(n,D,i,J=6,BETA=range(1,9),UMAX=12):
    h=5*D; u0=find_t(n,D,i); base=h**3-h
    for j in range(J):
        k=2*(u0+j*D); R=n-Q(k)-base
        if R<0: break
        assert R%D==0
        c=(R//D)%5
        for beta in BETA:
            b=beta*D//4
            for u in range(-UMAX,UMAX+1):
                for d in range(0,UMAX+1):
                    if (beta*u*d-c)%5: continue
                    if abs(u-d)>h-b or abs(u+d)>h+b: continue
                    W=(R-beta*D*u*d)//(5*D)-2*b*b-2*u*u-2*d*d
                    if W<0: continue
                    y=math.isqrt(W)
                    if y*y==W and y<=h: return (k,h,b,d,y,u)
    return None
if __name__=='__main__':
    i=int(sys.argv[1]); N=int(sys.argv[2]); D=2**i
    rng=random.Random(11); surv=0; ok=0; fails=[]
    while surv<N:
        n=rng.randrange(189*D**3,207*D**3-5*D+1)
        if not survivor(n,D,i): continue
        surv+=1; w=mixed(n,D,i)
        if w:
            k,h,b,d,y,u=w; r=n-Q(k)
            assert r==h**3-h+h*(2*b*b+2*u*u+2*d*d+y*y)+4*b*u*d
            ok+=1
        else: fails.append(n)
    print(f'i={i}: survivors sampled {surv}, mixed-centre certified {ok}, failed {len(fails)}', fails[:5])
