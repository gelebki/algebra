"""Exact automatic regions (Lean: fixedDirect_bounds) in units of D^2:
 v < 20, 16A <= (20-v)^3 D^2 with A = 4N_v, N_v = s - 125D^2 + 5 - 5v^2D^2/8  =>  s/D^2 in [125+5v^2/8, 125+5v^2/8+(20-v)^3/64] (up to O(1/D^2)).
Prints the union intersected with the band [187.5, 375], for all v and for v not = 0 mod 5."""
from fractions import Fraction as F
def union(vs):
    I=sorted((F(125)+F(5*v*v,8),F(125)+F(5*v*v,8)+F((20-v)**3,64)) for v in vs)
    out=[]
    for a,b in I:
        a=max(a,F(375,2)); 
        if b<a: continue
        if out and a<=out[-1][1]: out[-1]=(out[-1][0],max(out[-1][1],b))
        else: out.append((a,b))
    return out
for name,vs in (('all v<20',range(20)),('v not 0 mod 5',[v for v in range(20) if v%5])):
    U=union(vs); tot=sum(b-a for a,b in U)
    print(name,[(float(a),float(b)) for a,b in U],'covered fraction of band',float(tot/F(375,2)))
