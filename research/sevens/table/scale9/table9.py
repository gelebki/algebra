"""Exact class table for the REPORT18 subcell (M122 == 1 mod 3) with the nine size-valid shots at g = 9h/16
(sizes9.py):  6912 M = 12288 R0 - 729 A h^2 + 2304 B - 768 s r0^2 - 96 s^2 r0 h - 4 s^3 h^2 + 256 s.
Rows: (1,2,2) A=17,B=5 s=0..5, criterion Q3(M);  (1,1,2) A=10,B=4 s=10,11, criterion Q3(2M);  (1,1,1) A=3,B=3 s=13, Q3(M).
Classes: k mod 18, R0 mod 72 (R0 == 6 mod 8), even r0 mod 1728; valid for k >= 12."""
from collections import Counter
from rows import Q3, v2
SHOTS=[(17,5,s,'122') for s in range(6)]+[(10,4,10,'112'),(10,4,11,'112'),(3,3,13,'111')]
def crit_class(c,kind):     # criterion holds on the whole class c mod 64 ?
    if c==0 or v2(c)>3: return None          # undetermined
    return Q3(2*c) if kind=='112' else Q3(c)
def evaluate(kk,R0,r0):
    hm=pow(2,kk+36,27); out=[]
    for (A,B,s,kind) in SHOTS:
        odd=(12288*R0-729*A*hm*hm+2304*B-768*s*r0*r0-96*s*s*r0*hm-4*s**3*hm*hm+256*s)%27
        if odd: out.append(('cong',kind,s)); continue
        two=(12288*R0+2304*B-768*s*r0*r0+256*s)%(2**14)
        rhs=next(x for x in range(two,2**14*27,2**14) if x%27==0); M=(rhs//6912)%64
        c=crit_class(M,kind)
        out.append(('ok' if c else ('undet' if c is None else 'norm'),kind,s,M))
    return out
if __name__=="__main__":
    for kk in range(18):
        hm=pow(2,kk+36,27); C=Counter(); first=None
        for R0 in range(6,72,8):
            for r0 in range(0,1728,2):
                if (2*R0-r0*r0-r0*hm)%3: continue
                ev=evaluate(kk,R0,r0)
                if any(e[0]=='ok' for e in ev): C['covered']+=1
                else:
                    why='congruence' if all(e[0]=='cong' for e in ev) else ('norm' if all(e[0] in('cong','norm') for e in ev) else 'undetermined')
                    C['uncovered/'+why]+=1
                    if first is None: first=(R0,r0,[e for e in ev if e[0]!='cong'])
        print(f"k == {kk:2d} mod 18 (k mod 3 = {kk%3}): {dict(C)}" + (f"\n      first uncovered: R0 == {first[0]} mod 72, r0 == {first[1]} mod 1728; integral shots: {first[2]}" if first else ""))
