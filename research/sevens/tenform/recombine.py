import json, math
from fractions import Fraction as Fr
L27=math.log(27)
d=json.load(open('cands73.json'))
forms=[]
for c,ne,mx,g,k,good in d:
    if not good: continue
    Ts=[k_ for t,k_ in c if t=='T']; Ss=[k_ for t,k_ in c if t=='S']
    g=Fr(sum(x**3 for x in Ts),24)+Fr(sum(x**3 for x in Ss),3)
    kap=min([Fr(x**3,8) for x in Ts]+[Fr(x**3) for x in Ss])
    if g+kap<=g+Fr(4,3): continue
    nm='+'.join(f"{x}T" for x in Ts)+('+' if Ts and Ss else '')+'+'.join(f"{x}S" for x in Ss)
    lo=math.log(g+Fr(4,3)); hi=math.log(g+kap)
    forms.append((nm,lo%L27,hi-lo,mx,ne))
print(len(forms),"usable candidates")
# exact minimum circle cover via trying each start arc + greedy (optimal for circular-arc cover when started at every arc)
def cover_from(start, pool):
    nm,s,l,_,_=start; chosen=[nm]; end=s+l; goal=s+L27
    while end<goal:
        best=None
        for f in pool:
            for sh in (0,L27,-L27):
                a=f[1]+sh
                if a<=end and a+f[2]>end and (best is None or a+f[2]>best[0]): best=(a+f[2],f[0])
        if best is None: return None
        end=best[0]; chosen.append(best[1])
    return chosen
def mincover(pool):
    res=[c for c in (cover_from(f,pool) for f in pool) if c]
    m=min(len(c) for c in res); return m,[c for c in res if len(c)==m]
m,cs=mincover(forms); print("min cover size over all candidates:",m)
seen=set()
for c in cs:
    k=tuple(sorted(c))
    if k in seen: continue
    seen.add(k); print(" ",k)
# min cover restricted to H<=1e4, 1e5
for Hmax in (3000,1e4,3e4,1e5,1e6):
    pool=[f for f in forms if f[3]<=Hmax]
    try: m,cs=mincover(pool); print(f"H<= {Hmax}: {len(pool)} forms, min cover {m}:",sorted(cs[0]))
    except ValueError: print(f"H<= {Hmax}: {len(pool)} forms, no cover")
# which forms appear in every min cover? does any 5T+2S+2S-free cover exist?
for drop in ['5T+2S+2S']:
    pool=[f for f in forms if f[0]!=drop]; m,cs=mincover(pool); print("without",drop,":",m,sorted(cs[0]))
for f in sorted(forms,key=lambda f:f[3])[:15]: print(f"{f[0]:14s} H={f[3]:8d} #exc={f[4]:4d} logwidth={f[2]:.3f}")
