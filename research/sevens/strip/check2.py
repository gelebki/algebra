# Exact per-n checker. Input: an ORIGINAL n and dyadic D=2^i. Every slot k, residual r, scale H, rule verdict
# refers to that n.  Rules: centres (c1,c2,c3) at scale H, r = H*((C3 H^2 - C1)/3 + m), 0<=m<=cmin^3 H^2,
# m accepted by a PROVED sufficient condition (no representation search).
import random, math
def Q(k): return (k**3-k)//6
def NotExc(N):
    if N<=0: return N==0 and False
    while N%4==0: N//=4
    return N%8!=7
def safe456(m):
    if m%2: return False
    M=3*m//2
    return (M%4 in (0,3)) and NotExc(5*M)
RULES={ # name: (c, acceptance)
 '111':((1,1,1),lambda m: NotExc(m)),
 '112':((1,1,2),lambda m: NotExc(2*m)),
 '122':((1,2,2),lambda m: NotExc(m)),
 '123':((1,2,3),lambda m: NotExc(6*m)),
 '115':((1,1,5),lambda m: NotExc(5*m)),
 '114':((1,1,4),lambda m: NotExc(m) and m%8!=3),
 '156':((1,5,6),lambda m: m%2==0 and NotExc(30*m)),
 '456':((4,5,6),safe456),
 '225':((2,2,5),lambda m: m%8==7),
}
def sel(n,D):
    # u<D with Q(2u) = n mod D  (lift bit by bit)
    u=0; b=1
    while b<D:
        if (Q(2*u)-n)%(2*b): u+=b
        b*=2
    assert (Q(2*u)-n)%D==0
    return u
def slots(n,D,J=8):
    u=sel(n,D)
    for j in range(J):
        k=2*(u+j*D); q=Q(k)
        if q>n: break
        yield j,k,n-q
def try_rule(r,H,name):
    c,acc=RULES[name]; C3=sum(x**3 for x in c); C1=sum(c); cmin=min(c)
    if r%H: return 'div'
    t=3*(r//H)-C3*H*H+C1
    if t%3: return 'div3'
    m=t//3
    if m<0: return 'low'
    if m>cmin**3*H*H: return 'high'
    return 'ok' if acc(m) else 'local'
def check(n,D,rules=RULES,A=range(-6,4),J=8):
    reasons=[]
    for j,k,r in slots(n,D,J):
        for a in A:
            H=D*2**a if a>=0 else D//2**(-a)
            if H<1: continue
            for name in rules:
                v=try_rule(r,H,name)
                if v=='ok': return (j,k,a,name)
                reasons.append((j,a,name,v))
    return None, reasons
if __name__=='__main__':
    import sys
    i=int(sys.argv[1]); N=int(sys.argv[2]); lo,hi=float(sys.argv[3]),float(sys.argv[4])
    D=2**i; rng=random.Random(1)
    fails=0; used={}
    for _ in range(N):
        n=rng.randrange(int(lo*D**3),int(hi*D**3))
        w=check(n,D)
        if w[0] is None: fails+=1
        else: used[(w[0],w[2],w[3])]=used.get((w[0],w[2],w[3]),0)+1
    print('fails',fails,'of',N); print(sorted(used.items(),key=lambda x:-x[1])[:20])
