import sys, random
from fractions import Fraction as Fr
from collections import Counter
import exactcheck as X
Q=X.Q
k=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(int(sys.argv[3])); h=1<<k
lo=Fr(1,64)-Fr(2,1440000); hi=Fr(1,64)+Fr(2,1440000)
a0=int(lo*h)+1; a0+=(88-a0)%1728; cnt=(int(hi*h)-a0)//1728+1
need344=0; saved=Counter(); ex=[]
for _ in range(N):
    r0=a0+1728*random.randrange(cnt)
    Rlo=(Fr(17,16)-Fr(1,409600))*h*h-Fr(Q(r0),h); Rhi=(Fr(17,16)+Fr(1,409600))*h*h-Fr(Q(r0),h)
    a=int(Rlo)+1; a+=(150-a)%288; c=(int(Rhi)-a)//288+1
    R0=a+288*random.randrange(c); n=Q(r0)+h*R0
    sh=[s for s in X.shots(n,k,8) if s[6]]
    non=[s for s in sh if s[2]!=(3,4,4)]
    if not non:
        need344+=1; saved[tuple(sorted(set((s[0],s[1],s[3]) for s in sh)))]+=1
        if len(ex)<3: ex.append((r0,R0,n))
print(f"k={k}: {N} targets; not covered by any non-(3,4,4) odd shot with i<=8: {need344}")
print("their working (3,4,4) shots (sign,i,m):",saved.most_common(8))
print(ex)
