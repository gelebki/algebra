import random, sys
from lemmas import *
a=40; H=2**a; random.seed(4); g=int(sys.argv[1]); J=2**(g+1); N=int(sys.argv[2])
stats={'B':0,'B+L122':0,'tot':0}; surv=[]
for _ in range(N):
    t=8**g*(8**random.random()); n=int(t*H**3)+random.randrange(H**2)
    if n%4==0: continue
    stats['tot']+=1
    rows=abc(n,H,J)
    B=any(r['B'] for r in rows); B2=B or any(r['F']==(1,2,2) and L122(r['m'],r['h']) for r in rows)
    stats['B']+=not B; stats['B+L122']+=not B2
    if not B2: surv.append((n,rows))
print(f"g={g}, n!=0 mod 4, {stats['tot']} targets: fail B={stats['B']}, fail B+L122={stats['B+L122']}")
# survivors: features of C-candidates
from collections import Counter
feat=Counter(); best=Counter()
for n,rows in surv:
    cs=[r for r in rows if r['C']]
    for F in FORMS:
        rs=[r['r'] for r in cs if r['F']==F]
        best[(F, 'none' if not rs else ('<=1.5' if min(rs)<=1.5 else ('<=3' if min(rs)<=3 else '>3')))]+=1
    for r in cs:
        if r['F']==(1,1,1) and r['r']<=3:
            k=r['m']
            while k%4==0 and k>0: k//=4
            feat[('111', 'm mod3='+str(r['m']%3), 'm mod4='+str(r['m']%4), 'ratio<=1.5' if r['r']<=1.5 else 'ratio>1.5')]+=1
print("survivors: min m/h^2 per form:",dict(best))
print("survivors' (1,1,1) candidates with m/h^2<=3, by class:",dict(feat))
print("first survivors:",[s[0] for s in surv[:3]])
