import itertools, sys, collections
from math import isqrt
def rots(p):
    out=set()
    r=isqrt(p)
    for q in itertools.product(range(-r,r+1),repeat=4):
        if sum(t*t for t in q)!=p: continue
        q0,q1,q2,q3=q
        M=((q0*q0+q1*q1-q2*q2-q3*q3, 2*(q1*q2-q0*q3), 2*(q1*q3+q0*q2)),
           (2*(q1*q2+q0*q3), q0*q0-q1*q1+q2*q2-q3*q3, 2*(q2*q3-q0*q1)),
           (2*(q1*q3-q0*q2), 2*(q2*q3+q0*q1), q0*q0-q1*q1-q2*q2+q3*q3))
        out.add(M)
    return [(p,M) for M in out]
def apply(M,v): return tuple(sum(M[i][j]*v[j] for j in range(3)) for i in range(3))
def stuck(v,S):
    x=v[0]; m=sum(t*t for t in v)
    for p,M in S:
        w=apply(M,v)
        if any(c%p for c in w): continue
        w=tuple(c//p for c in w)
        e=[c for c in w if c%2==0]
        assert len(e)==1
        if abs(e[0])<abs(x): return False
    return True
S3=rots(3); S5=rots(5); S7=rots(7)
LIM=int(sys.argv[1])
for name,S in (('norm3',S3),('norm3+5',S3+S5),('norm3+5+7',S3+S5+S7),('norm3+7',S3+S7)):
    cnt=collections.Counter(); ex=[]
    for m in range(2,LIM,8):
        for x in range(0,isqrt(m)+1,2):
            if 2*x*x<=m: continue
            rest=m-x*x
            for p in range(1,isqrt(rest)+1,2):
                q2=rest-p*p; q=isqrt(q2)
                if q*q!=q2 or q%2==0 or q<p: continue
                if stuck((x,p,q),S):
                    cnt[m%3]+=1
                    if len(ex)<6: ex.append((m,x,p,q))
    print(name,'stuck vectors (2x^2>m) by m mod 3:',dict(cnt),'examples',ex)
