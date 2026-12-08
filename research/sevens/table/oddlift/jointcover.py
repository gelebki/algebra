"""Joint (Vieta-linked) cover.  Proved relation (REPORT23 §3): for 4 | n and r0 the even root, the two odd roots in
[0,h) satisfy r_+ + r_- == -r0 (mod h), hence tau_- = frac(-2t - tau_+), t = r0/(2h) in [1/128 -+ 1/1440000].
mu_+ and mu_- are treated as INDEPENDENT free parameters (sufficient cover).
A target escapes the menu only if (tau_+, mu_+) lies in a + hole AND (tau_-, mu_-) lies in a - hole.  So a + hole
cell is closed when the whole tau_- interval it induces misses every - hole cell (then every mu_- is covered).
Usage: jointcover.py E maxI maxdepth"""
import sys
sys.argv=[sys.argv[0]]+sys.argv[1:4]+['+-']
exec(open('oddcover2.py').read().split('if __name__=="__main__":')[0])
from fractions import Fraction as Fr
tlo=Fr(1,128)-Fr(1,1440000); thi=Fr(1,128)+Fr(1,1440000)
def minus_interval(c):
    t1,t2=c   # tau_- in [-2thi - t2, -2tlo - t1] mod 1 ; split if it wraps
    u1=-2*thi-t2; u2=-2*tlo-t1
    import math
    k=math.floor(u1); u1-=k; u2-=k
    return [(u1,min(u2,Fr(1)))]+([(Fr(0),u2-1)] if u2>1 else [])
def hits(intervals,holes):
    return [(c,u) for (c,u) in holes for (a,b) in intervals if c[0]<b and a<c[1]]   # open overlap
cache={}; bad=[]; ncert=0
for jj in range(512):
    r0c=88+1728*jj; nmod=Q(r0c)%2**14; rt=roots(nmod,E+3)
    ap=rt[1]%2**(E+1); am=rt[-1]%2**(E+1)
    for key in ((1,ap),(-1,am)):
        if key not in cache: cache[key]=cover_sign(key[1])
    hp=cache[(1,ap)]; hm=cache[(-1,am)]
    open_=[(c,u,hits(minus_interval(c),hm)) for (c,u) in hp]
    open_=[x for x in open_ if x[2]]
    if open_: bad.append((jj,r0c,open_))
    else: ncert+=1
print(f"E={E} maxI={maxI} depth={maxdepth}: + holes per class ~{len(hp)}, - holes ~{len(hm)}; r0 classes jointly certified {ncert}/512")
for jj,r0c,o in bad[:3]:
    print(f"  r0 == {r0c} mod {2**15*27}: {len(o)} open + cells; first: tau+ in [{float(o[0][0][0]):.6f},{float(o[0][0][1]):.6f}] meets - cells {[(float(c[0]),float(c[1])) for c,u in o[0][2][:3]]}")
