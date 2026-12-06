import collections, sys
from sel3 import Q, ok122, exc
print('Q(k) mod 5 values:',sorted(set(Q(k)%5 for k in range(0,200,2))), ' Q(k) mod 81 values (even k):',len(set(Q(k)%81 for k in range(0,2*81*6,2))))
D=int(sys.argv[1]); E=D//16; H5=5*D; H81=81*E
lo=189*D**3; hi=207*D**3-5*D
ks=list(range(0,6*D,2)); Qk={k:Q(k) for k in ks}
byD={}
for k in ks: byD.setdefault(Qk[k]%D,[]).append(k)
def eq_ok(n,H):
    reasons=set()
    for k in ks:
        q=Qk[k]
        if q>n: continue
        if (n-q)%H: continue
        m=(n-q)//H-H*H+1
        if not(0<=m<=H*H): reasons.add('size'); continue
        if exc(m): reasons.add('exceptional'); continue
        return 'ok'
    return 'exceptional' if 'exceptional' in reasons else ('size' if reasons else 'divisibility')
stats=collections.Counter(); ex=[]
for n in range(lo,hi+1):
    c=byD.get(n%D,[])
    if any(((n-Qk[k])//D)%3==1 for k in c if Qk[k]<=n): continue   # not blind
    if n%5 not in (2,3): continue
    r81=eq_ok(n,H81)
    stats[r81]+=1
    if r81!='ok' and len(ex)<3: ex.append((n,n%81,r81))
tot=sum(stats.values())
print(f'D={D}: blind and n=2,3 mod 5: {tot}; at 81D/16: {dict(stats)}; rescued {stats["ok"]/tot:.4f}; examples {ex}')
# divisibility failures by n mod 81
dv=collections.Counter()
for n in range(lo,hi+1,1):
    pass
