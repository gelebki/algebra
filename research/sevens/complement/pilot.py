"""Frozen-interval complement experiment (pointwise, exact).
n = 1 mod 4, 127.5 g^3 <= n < 128 g^3, g = 2^i, D = g/4.  Dyadic construction: n = tet(2t) + D*S, t < D unique;
seventh index k = 2(t + jD), j = 0..63; residual r = n - tet(k); scales H = D*2^dd, dd = 0..4.
Rule (centres c, cap, predicate P): m = (3r + S1*H - S3*H^3)/(3H) integer, 0 <= m, cap test, P(m) exact."""
import random, sys, json
from math import isqrt
def tet(y): return (y+1)*y*(y-1)//6
def exc(N):
    if N<=0: return N!=0
    while N%4==0: N//=4
    return N%8==7
def nonexc(N): return not exc(N)
# name: (centres, cap test(m,H), predicate)
R={
 'A111':((1,1,1),lambda m,H:m<=H*H,lambda m:nonexc(m)),
 'R115':((1,1,5),lambda m,H:m<=H*H,lambda m:nonexc(5*m)),
 'R144c1':((1,4,4),lambda m,H:m<=H*H,lambda m:m%4 in(0,1) and nonexc(m)),
 'R144':((1,4,4),lambda m,H:m<=3*H*H,lambda m:m%4==0 and nonexc(m)),
 'R225':((2,2,5),lambda m,H:m<=8*H*H,lambda m:m%8==7),
 'R258':((2,5,8),lambda m,H:m<=8*H*H,lambda m:m%8==7),
 'R445':((4,4,5),lambda m,H:m<=64*H*H,lambda m:m%4==0 and nonexc(5*m)),
 'R112':((1,1,2),lambda m,H:m<=H*H,lambda m:nonexc(2*m)),
 'R122':((1,2,2),lambda m,H:m<=H*H,lambda m:nonexc(m)),
}
BASE=list(R)
NEW={
 'O445_5':((4,4,5),lambda m,H:m<=64*H*H,lambda m:m%20==5),
 'O445_9':((4,4,5),lambda m,H:m<=64*H*H,lambda m:m%36==9),
}
OLD={
 'R455':((4,5,5),lambda m,H:m<=64*H*H,lambda m:m%4==0 and m%5 in(0,1,4) and nonexc(m)),
 'B111':((1,1,1),lambda m,H:5*m<=6*H*H,lambda m:m%3!=1 and nonexc(m)),
 'L112':((1,1,2),lambda m,H:2*m<=3*H*H,lambda m:m%2==0 and nonexc(2*m)),
 'L122a':((1,2,2),lambda m,H:m<=3*H*H,lambda m:m%4 in(0,3) and nonexc(m)),
 'F236':((2,3,6),lambda m,H:m<=8*H*H,lambda m:m%3!=1 and nonexc(m)),
}
ALL={**R,**NEW,**OLD}
def find_t(n,D,l):
    t=0
    for k in range(l):
        for bit in (0,1):
            c=t|(bit<<k)
            if (tet(2*c)-n)%(2**(k+1))==0: t=c; break
    assert (tet(2*t)-n)%D==0
    return t
def mval(r,H,c):
    S3=sum(x**3 for x in c); S1=sum(c)
    num=3*r+S1*H-S3*H**3
    if num<0 or num%(3*H): return None
    return num//(3*H)
def dyadic_hits(n,i,names):
    g=2**i; D=g//4; l=i-2
    t=find_t(n,D,l)
    hits=set(); seen_odd={}
    for j in range(64):
        k=2*(t+j*D); r=n-tet(k)
        if r<=0: break
        for dd in range(5):
            H=D<<dd
            for nm in names:
                c,cap,P=ALL[nm]
                m=mval(r,H,c)
                if m is None or not cap(m,H): continue
                if P(m): hits.add(nm)
    return hits,t
# Watson residual: k free, M = 3^b, M | r, 4r < M^3 < 8r
def icbrt(x):
    y=int(round(x**(1/3))) if x<2**1000 else 1<<((x.bit_length()+2)//3)
    while y**3>x: y-=1
    while (y+1)**3<=x: y+=1
    return y
def kmax_Q_le(X):  # largest k with tet(k) <= X
    k=icbrt(6*X)+2
    while tet(k)>X: k-=1
    while tet(k+1)<=X: k+=1
    return k
def roots3(n,b):
    # k mod 3^(b+1) with k^3 - k = 6n mod 3^(b+1); lift each class mod 3 (derivative 3k^2-1 = -1 mod 3)
    mod=3**(b+1); out=[]
    for k0 in range(3):
        k=k0; p=3
        while p<mod:
            p3=p*3
            for d in range(3):
                kk=k+d*p
                if (kk**3-kk-6*n)%p3==0: k=kk; break
            p=p3
        out.append(k%mod)
    return out
def watson(n):
    res=[]
    b=1
    while True:
        M=3**b
        if M**3//8>=n: break
        # need r in (M^3/8, M^3/4) exclusive with strict ineqs 4r<M^3<8r, r=n-Q(k)
        # Q(k) in (n - M^3/4, n - M^3/8)
        lo_r=M**3//8+1; hi_r=(M**3-1)//4   # 8r > M^3 <=> r >= floor(M^3/8)+1 ; 4r < M^3 <=> r <= (M^3-1)//4
        if lo_r<=hi_r and hi_r>0:
            Qhi=n-lo_r; Qlo=n-hi_r
            if Qhi>=0:
                klo=kmax_Q_le(Qlo-1)+1 if Qlo>0 else 0
                khi=kmax_Q_le(Qhi)
                if klo<=khi:
                    P=3**(b+1)
                    for rt in roots3(n,b):
                        k=klo+((rt-klo)%P)
                        if k<=khi:
                            r=n-tet(k); assert r%M==0 and 4*r<M**3<8*r
                            res.append((b,k))
        b+=1
    return res
def sample(i,N,seed):
    rng=random.Random(seed); g=2**i
    lo=(255*g**3)//2; hi=128*g**3
    out=[]
    while len(out)<N:
        n=rng.randrange(lo,hi)
        n-= (n-1)%4
        if n>=lo: out.append(n)
    return out
if __name__=='__main__':
    i=int(sys.argv[1]); N=int(sys.argv[2]); seed=int(sys.argv[3])
    ns=sample(i,N,seed)
    miss=[]; stats={}
    for n in ns:
        h,t=dyadic_hits(n,i,BASE)
        if not h: miss.append(n)
    print(f'i={i} N={N} seed={seed}: baseline misses {len(miss)}')
    other=list(NEW)+list(OLD)
    rec=[]
    for n in miss:
        h,t=dyadic_hits(n,i,other)
        w=watson(n)
        rec.append({'n':n,'t':t,'hits':sorted(h),'watson':w})
    for nm in other:
        print(nm, sum(nm in x['hits'] for x in rec), 'exclusive', sum(x['hits']==[nm] and not x['watson'] for x in rec))
    print('new two', sum(bool(set(x['hits'])&set(NEW)) for x in rec), 'both', sum(set(NEW)<=set(x['hits']) for x in rec))
    print('any quadratic', sum(bool(x['hits']) for x in rec))
    print('watson', sum(bool(x['watson']) for x in rec), 'watson-exclusive', sum(bool(x['watson']) and not x['hits'] for x in rec))
    print('remaining failures', sum(not x['hits'] and not x['watson'] for x in rec))
    json.dump(rec,open(f'pilot_{i}_{seed}.json','w'),default=str)
