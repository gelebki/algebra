# Task 5: end-to-end exact construction on random n in [1e12,1e25] using ONLY the certified option logic
# (forms.json: {2,3}-smooth Kim scalings, Hensel certificates mod 2^7 and 3^6).  For the chosen certified option we
# find an explicit representation of K (sum-of-two-squares via factoring), rebuild 7 tetrahedral numbers, check exactly.
import random, sys, math
from evaln import load, options
from common import Q, T
def is_prime(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0: return n==p
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def rho(n):
    if n%2==0: return 2
    while True:
        y=random.randrange(1,n); c=random.randrange(1,n); m=128; g=r=q=1
        while g==1:
            x=y
            for _ in range(r): y=(y*y+c)%n
            k=0
            while k<r and g==1:
                ys=y
                for _ in range(min(m,r-k)): y=(y*y+c)%n; q=q*abs(x-y)%n
                g=math.gcd(q,n); k+=m
            r*=2
        if g==n:
            g=1
            while g==1: ys=(ys*ys+c)%n; g=math.gcd(abs(x-ys),n)
        if g!=n: return g
def factor(n,out):
    if n==1: return
    for p in (2,3,5,7,11,13):
        while n%p==0: out[p]=out.get(p,0)+1; n//=p
    if n==1: return
    if is_prime(n): out[n]=out.get(n,0)+1; return
    d=rho(n); factor(d,out); factor(n//d,out)
def two_sq_prime(p):
    if p==2: return (1,1)
    # sqrt(-1) mod p
    while True:
        a=random.randrange(2,p); t=pow(a,(p-1)//4,p)
        if t*t%p==p-1: break
    a,b=p,t; lim=math.isqrt(p)
    while b>lim: a,b=b,a%b
    c=math.isqrt(p-b*b); assert b*b+c*c==p
    return (b,c)
def two_squares(m):
    """return (y,z) with y^2+z^2=m, or None"""
    if m==0: return (0,0)
    f={}; factor(m,f)
    x,y=1,0; sc=1
    for p,e in f.items():
        if p%4==3:
            if e%2: return None
            sc*=p**(e//2)
        else:
            a,b=two_sq_prime(p)
            for _ in range(e): x,y=x*a-y*b,x*b+y*a
    return (abs(x)*sc,abs(y)*sc)
def rep(f,K):
    f=list(f)
    for i in range(3):
        for j in range(i+1,3):
            if f[i]==f[j]:
                (t,k)=f[i]; (t3,k3)=f[3-i-j]
                x3=0
                while True:
                    v3=k3*(T(x3) if t3=='T' else x3*x3)
                    if v3>K: return None
                    m=K-v3
                    if m%k==0:
                        m//=k
                        if t=='S':
                            s=two_squares(m)
                            if s: return {i:s[0],j:s[1],3-i-j:x3}
                        else:
                            s=two_squares(8*m+2)
                            if s: return {i:(s[0]-1)//2,j:(s[1]-1)//2,3-i-j:x3}
                    x3+=1
    return None
F=load()
random.seed(int(sys.argv[1])); trials=int(sys.argv[2]); done=0; skipped=0
for it in range(trials):
    n=random.randrange(10**12,10**25)
    o=options(n,F)
    if not o: print("NO CERTIFIED OPTION for n =",n); skipped+=1; continue
    o=[z for z in o if len(set(z[1]))<3]
    if not o: print("no certified option with a repeated coefficient; n =",n); skipped+=1; continue
    b,f,jr,w,K,ok=min(o,key=lambda z:z[4]); r=3**b
    v=rep(f,K)
    assert v is not None, ("certified K not represented?!",n,f,K)
    args=[w]
    for idx,(t,k) in enumerate(f):
        x=v[idx]
        if t=='T': s=k*r; R=(s-1)//2; args+=[R+1+x,R-x]
        else: R=k*r; args+=[R+x,R-x]
    assert all(a>=-1 for a in args) and sum(Q(a) for a in args)==n
    done+=1
    if it<5: print("n=%d  scale b=%d form %s  K=%d  args=%s  tetrahedral=%s"%(n,b,f,K,args,[Q(a) for a in args]))
print("verified",done,"of",trials,"random n in [1e12,1e25]; skipped",skipped)
