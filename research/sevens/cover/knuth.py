import sys, random, statistics
import tree
from tree import *
from collections import Counter
def probe(B,rng,maxdepth=80):
    prod=1; size=1; depth=0; whats=[]
    while True:
        needs=[]; leaf=False
        for c in cands(B):
            st,what=evaluate(B,*c)
            if st=='ok': leaf=c; break
            if st=='need':
                if isinstance(what,tuple) and what[0]=='cont':
                    if (B.T[1]-B.T[0])<MINW*64 and max(B.f0[1]-B.f0[0],B.fp[1]-B.fp[0])<MINW: continue
                needs.append((c,what))
        if leaf: return size,depth,'leaf',whats,leaf
        if not needs or depth>=maxdepth: return size,depth,'FAIL',whats,B
        cnt=Counter()
        for c,w in needs:
            key=w if not (isinstance(w,tuple) and w[0]=='O' and w[1]==2) else ('O',0 if B.O[0][1]<=B.O[1][1] else 1)
            cnt[key]+=1
        what=max(cnt.items(),key=lambda kv:(kv[1], 0 if (isinstance(kv[0],tuple) and kv[0][0]=='cont') else 1))[0]
        kids=split(B,what); whats.append(what)
        if len(kids)>1:
            prod*=len(kids); size+=prod; depth+=1
        B=rng.choice(kids)
T1,T2=sys.argv[1],sys.argv[2]; N=int(sys.argv[3])
rng=random.Random(1); sizes=[]; depths=[]; fails=0; leafc=Counter(); wc=Counter()
for _ in range(N):
    s,d,kind,whats,x=probe(root(T1,T2),rng)
    sizes.append(s); depths.append(d)
    if kind=='FAIL': fails+=1
    else: leafc[(x[0],x[1],['even','odd+','odd-'][x[2]],x[3],x[4][0])]+=1
    for w in whats: wc[str(w)]+=1
print('est. tree size mean',f'{statistics.mean(sizes):.3g}','median',statistics.median(sizes),'max',max(sizes))
print('depth mean',statistics.mean(depths),'max',max(depths),'fails',fails)
print('leaf rules',leafc.most_common(12))
print('split vars',wc.most_common(15))
