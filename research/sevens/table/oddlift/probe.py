"""Sample actual subclass targets (random r0 in class + frozen interval, random R0 in class), compute their parameters
(tau_+, mu_+ mod 2^8) and test the menu exactly with restricted settings, to see which escape and which shots save them."""
import sys, random
from fractions import Fraction as Fr
from collections import Counter
import exactcheck as X
Q=X.Q
k=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(int(sys.argv[3])); h=1<<k
lo=Fr(1,64)-Fr(2,1440000); hi=Fr(1,64)+Fr(2,1440000)
a0=int(lo*h)+1; a0+=(88-a0)%1728; cnt=(int(hi*h)-a0)//1728+1
fail_noi=Counter(); fail_all=0; first=Counter(); tauhist=Counter(); ex=None
for _ in range(N):
    r0=a0+1728*random.randrange(cnt)
    Rlo=(Fr(17,16)-Fr(1,409600))*h*h-Fr(Q(r0),h); Rhi=(Fr(17,16)+Fr(1,409600))*h*h-Fr(Q(r0),h)
    a=int(Rlo)+1; a+=(150-a)%288; c=(int(Rhi)-a)//288+1
    R0=a+288*random.randrange(c); n=Q(r0)+h*R0
    rt=X.odd_roots(n,k); tp=Fr(rt[1],h); tm=Fr(rt[-1],h)
    assert (rt[1]+rt[-1]+r0)%h==0
    sh=[s for s in X.shots(n,k,6) if s[6]]
    if not sh: fail_all+=1; ex=(r0,R0,n); continue
    plus4=[s for s in sh if s[0]==1 and s[1]<=4 and s[2]!=(3,4,4)]
    any4=[s for s in sh if s[1]<=4 and s[2]!=(3,4,4)]
    if not plus4: tauhist[round(float(tp),2)]+=1
    if not any4: fail_noi[(round(float(tp),3))]+=1; first[tuple(sorted(set((s[0],s[1],s[2]) for s in sh)))[:2]]+=1
print(f"k={k}: {N} targets; escaping whole menu (i<=6, with (3,4,4)): {fail_all}")
print("not covered by + sign, i<=4, menu w/o (3,4,4): tau+ histogram",sorted(tauhist.items())[:20], sum(tauhist.values()))
print("not covered by either sign i<=4 w/o (3,4,4):",sum(fail_noi.values()), "; saved by:",first.most_common(6))
if ex: print("EXAMPLE escaping:",ex)
