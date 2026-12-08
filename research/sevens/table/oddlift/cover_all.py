"""Run the cover3.py certificate on every REPORT22 residual class (tree_holes_all.pkl: (k mod 18, R0 mod 144, r0 mod 1728)).
Class constants used by the 3-adic part: R0 mod 9, r0 mod 54, h = 2^k mod 54 (k mod 18).  2-adic part: r0 refined
mod 2^15*27 (512 subclasses) -> odd-root classes (a_+, a_-) mod 2^(E+1).  Usage: cover_all.py E maxI maxdepth"""
import sys, pickle
src=open('cover3.py').read().split('if __name__=="__main__":')[0]
exec(src)
H=pickle.load(open('tree_holes_all.pkl','rb'))
not4=[x for x in H if Q(x[2])%4]
print(f"residual classes: {len(H)};  with 4 !| n (r0 !== 0 mod 8): {len(not4)}")
def set_class(kk,R0c,r0c):
    global n9,h_54,R0_9,r0_54,KK
    KK=kk; R0_9=R0c%9; r0_54=r0c%54; h_54=pow(2,kk+54,54)
    n9=(Q(r0_54)+h_54*R0_9)%9
cache={}; bad=[]; ncl=0
for (kk,R0c,r0c,m9,st) in H:
    set_class(kk,R0c,r0c)
    pairs=set()
    for jj in range(512):
        rt=roots(Q(r0c+1728*jj)%2**14,E+3); pairs.add((rt[1]%2**(E+1),rt[-1]%2**(E+1)))
    ok=True
    for (ap,am) in sorted(pairs):
        key=(kk,R0_9,r0_54,ap,am)
        if key not in cache:
            cache[key]=cover_class(ap,am)
        if cache[key]: ok=False; bad.append((kk,R0c,r0c,ap,am,cache[key][:2]))
    ncl+=ok
print(f"E={E} maxI={maxI} depth={maxdepth}: classes certified {ncl}/{len(H)}; distinct keys {len(cache)}")
for b in bad[:6]: print("  NOT certified:",b[:5],[(float(c[0]),float(c[1]),e) for c,e in b[5]])
