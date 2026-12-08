"""Count exact grid-cell overlap with the two Lean-verified strip families."""
import sys
from collections import Counter

D = 32768
S = 6 * 4096**3

def strip(x):
    return (max(D, (64*(S+(x+1)**3)+S-1)//S),
            min(8*D, 64*(1999*S+1000*x**3)//(1000*S)))

bounds = {x: strip(x) for x in range(59467, 2*D)}
bounds.update({x: strip(x+2*D) for x in range(53540)})
assert len(bounds) == 6069+53540
certified = sum(max(0, b-a) for a,b in bounds.values())
assert certified == 3520754
events = [[] for _ in range(2*D+1)]
for filename in sys.argv[1:]:
    with open(filename) as lines:
        for line in lines:
            fields = line.split()
            if len(fields)!=6 or fields[0]!='C':
                continue
            l,r,b,t,d = map(int, fields[1:])
            assert d==D and 0<=l<r<=2*D and D<=b<t<=8*D
            events[l].append((b,t,1))
            events[r].append((b,t,-1))
active = Counter()
overlap = 0
for x in range(2*D):
    for b,t,i in events[x]:
        active[b,t] += i
        if not active[b,t]:
            del active[b,t]
    L,U = bounds.get(x,(0,0))
    if L>=U:
        continue
    end = L
    for b,t in sorted(active):
        if b>=U:
            break
        b=max(b,L); t=min(t,U)
        if t>max(b,end):
            overlap += t-max(b,end)
            end=t
print(f'Lean family: {certified:,} cells')
print(f'Overlap with supplied computational certificate: {overlap:,} cells')
