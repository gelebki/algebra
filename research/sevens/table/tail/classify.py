"""REPORT24 §3: failure mechanism of every in-window menu shot at the h = 2^60 miss (exact quotients).
Since the class residues mod 2^4 (and the integrality) equal the witness's, the mechanisms hold on the whole
certified family.  A 2^s-scaled row at g is the base row at g' = 2^s g, integral there iff 2^s | M: a
'not integral at base scale' failure is not a separate shot."""
import sys, re, io, contextlib
from collections import Counter
from shots import v2
with contextlib.redirect_stdout(io.StringIO()):
    exec(open('tailmiss.py').read())
def why(name,M):
    t=tuple(int(x) for x in re.findall(r'\d+',name))
    if t==(3,4,4): return f'norm (3,4,4): M mod 4 = {M%4}' if M%4 in (1,2) else f'norm (3,4,4): 3-adic, M mod 9 = {M%9}'
    s=v2(t[0]); base=tuple(x>>s for x in t)
    if M%(1<<s): return f'redundant: base {base} at 2^{s}g not integral'
    Mp=M>>s
    if base==(1,1,2):
        o=2*Mp
        while o%4==0: o//=4
        return f'norm (1,1,2): 2M = 4^a(8b+7)' if o%8==7 else 'other'
    o=Mp
    while o%4==0: o//=4
    if o%8==7: return f'norm {base}: Legendre 4^a(8b+7)'
    if base==(1,1,4) and Mp%8==3: return 'norm (1,1,4): M == 3 mod 8'
    if base==(1,4,4) and Mp%4 in (2,3): return f'norm (1,4,4): M == {Mp%4} mod 4'
    return 'other'
C=Counter()
for lab,fam in (('d=1',F),('d=3',family(3,12,ext=True)),('d=9',family(9,12,ext=True))):
    for x in fam:
        w=why(x[1],x[4]) if x[6] else 'REPORT18 ext: M\'%4 or M\'%3 fails' 
        C[(lab,w.split(':')[0])]+=1
        if not w.startswith('redundant'): print(f"{lab} i={x[0]:2d} {x[1]:>12} s={x[2]:>4} M/g^2={float(x[5]):9.4f}  {w}")
print()
for k,v in sorted(C.items()): print(f"  {k[0]} {k[1]}: {v}")
