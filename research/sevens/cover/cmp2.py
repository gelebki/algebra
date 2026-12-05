import random, sys
from cert2 import *
a=int(sys.argv[1]); N=int(sys.argv[2]); d=int(sys.argv[3]); random.seed(int(sys.argv[4])); H=2**a
sets={'D(A,B,L122)':dict(lemmas=('A','B','L122')),'D+L112':dict(lemmas=('A','B','L122','L112')),
      'D+L112+236':dict(lemmas=('A','B','L122','L112','F236')),'236 only':dict(lemmas=('F236',)),
      'formal(Lean now)':dict(mode='formal')}
fails={k:[0,0,0,0] for k in sets}; tot=[0]*4; C_fail=[0]*4
for _ in range(N):
    t=8**(3+random.random()); n=int(t*H**3)+random.randrange(H**2); c=n%4; tot[c]+=1
    for k,kw in sets.items():
        if not with_depth(n,H,d,**kw): fails[k][c]+=1
print(f"a={a} depth={d} N={N} per-class totals {tot}")
for k,v in fails.items(): print(f"   {k:18s} failures by n mod 4: {v}  rates {[round(x/max(1,t),3) for x,t in zip(v,tot)]}")
