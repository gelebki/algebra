from windows import *
import math, itertools
L27=math.log(27)
def arcs(names):
    out=[]
    for nm in names:
        g,k=asym(FORMS[nm]); lo=math.log(g+Fr(4,3)); hi=math.log(g+k)
        s=lo%L27; out.append((s,s+hi-lo)); out.append((s+L27,s+hi-lo+L27))
    return out
def gaps(names):
    merged=[]
    for x,y in sorted(arcs(names)):
        if merged and x<=merged[-1][1]: merged[-1][1]=max(merged[-1][1],y)
        else: merged.append([x,y])
    gs=[]; pos=L27
    for x,y in merged:
        if y<=pos: continue
        if x>pos: gs.append((pos,min(x,2*L27)))
        pos=max(pos,y)
        if pos>=2*L27: break
    if pos<2*L27: gs.append((pos,2*L27))
    return [(a-L27,b-L27) for a,b in gs if b>a]
def show(g):  # report gap as lambda-range mod 27 normalised to [1,27)
    return [(round(math.exp(a),4),round(math.exp(b),4), round(b-a,5)) for a,b in g]
names=list(FORMS)
print("all ten gaps:",show(gaps(names)))
for nm in names: print(f"drop {nm:12s}:", show(gaps([x for x in names if x!=nm])))
for size in range(1,11):
    sols=[c for c in itertools.combinations(names,size) if not gaps(list(c))]
    if sols:
        print("min covering subset size",size,"count",len(sols))
        for s in sols: print("  ",s)
        break
# slack: smallest margin of the 10-form cover (max over shrink eps such that still covered)
def covered_with(names,eps):
    global arcs
    return None
