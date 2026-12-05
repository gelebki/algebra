"""Single rule table shared by the point checker and the interval checker.
Each rule = (name, form F, lambda (max m/h^2, Fraction), residue predicate on m, Lean theorem).
Only rules with a Lean theorem are listed; L122's m%4 in {1,2} branch is deliberately absent (paper only)."""
from fractions import Fraction as Fr
from classify import good, classify
def notexc(m): return good(m,'s3')          # NotExc m
def notexc2(m): return good(m,'s112')       # NotExc (2m)
RULES=[
 ('A111',(1,1,1),Fr(1),  lambda m: notexc(m),                       'seven_A'),
 ('B111',(1,1,1),Fr(6,5),lambda m: notexc(m) and m%3!=1,            'seven_B'),
 ('A122',(1,2,2),Fr(1),  lambda m: notexc(m),                       'seven_122_small'),
 ('L122a',(1,2,2),Fr(3), lambda m: notexc(m) and m%4 in (0,3),      'seven_122'),
 ('A112',(1,1,2),Fr(1),  lambda m: notexc2(m),                      'seven_112_small'),
 ('L112',(1,1,2),Fr(3,2),lambda m: notexc2(m) and m%2==0,           'seven_112'),
 ('F236',(2,3,6),Fr(8),  lambda m: notexc(m) and m%3!=1,            'seven_236'),
]
FORMS=sorted(set(r[1] for r in RULES))
def accepts(F,m,h):
    """names of rules accepting (F,m,h) (exact point test)."""
    if m<0: return []
    return [nm for nm,FF,lam,pred,_ in RULES if FF==F and m*lam.denominator<=lam.numerator*h*h and pred(m)]
# interval form: residue status of a rule given m mod 3*2^s (sound: 'def','poss','bad')
def rule_status(name,r2,s,r3):
    """r2 = m mod 2^s, r3 = m mod 3. Returns 'def' (accepts every m in the class), 'bad' (none), 'poss'."""
    if name in ('B111','F236') and r3==1: return 'bad'
    if name=='L122a':
        if s<2: return 'poss'
        if r2%4 not in (0,3): return 'bad'
    if name=='L112':
        if s<1: return 'poss'
        if r2%2: return 'bad'
    return classify(r2,s,'s112' if name in ('A112','L112') else 's3')
