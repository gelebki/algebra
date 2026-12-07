"""Diagnose uncovered subcell classes for the g = 9h/16 shot: for each class, how many s in 0..5 pass integrality
(27 | RHS), and for those, whether M mod 64 is Legendre-bad (definitely 4^a(8b+7)) or undetermined (v2(M) >= 4)."""
from collections import Counter
exec(open('classes9.py').read().split("res={}")[0])
for kk in (0,3,1,2):
    hm=pow(2,kk+36,27); C=Counter()
    for R0 in range(6,72,8):
        for r0 in range(0,1728,2):
            if (2*R0-r0*r0-r0*hm)%3: continue
            ints=[]; 
            for s in range(6):
                odd=(12288*R0-12393*hm*hm+11520-768*s*r0*r0-96*s*s*r0*hm-4*s**3*hm*hm+256*s)%27
                if odd: continue
                two=(12288*R0+11520-768*s*r0*r0+256*s)%(2**14)
                rhs=next(x for x in range(two,2**14*27,2**14) if x%27==0); M=(rhs//6912)%64
                ints.append('good' if GOOD[M] else ('undet' if M%16==0 else 'bad7'))
            if 'good' in ints: C['covered']+=1
            elif not ints: C['fails at congruence (no s integral)']+=1
            else: C['integral s exist, all norm-bad: '+','.join(sorted(set(ints)))]+=1
    print(f"k == {kk} mod 18:",dict(C))
