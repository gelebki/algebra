"""Deterministic verifier for REPORT24.  `python3 verify.py` (about 2 min); `python3 verify.py --full` adds the exact
729-subclass 3-adic study and the per-prime e_p table (about 20 min on 4 cores).  Every check asserts its expected
exact value; any mismatch raises."""
import subprocess, sys, re, os
FULL='--full' in sys.argv
here=os.path.dirname(os.path.abspath(__file__)); os.chdir(here)
def run(cmd,env=None,cwd=None):
    e=dict(os.environ); e.update(env or {})
    return subprocess.run(cmd,shell=True,capture_output=True,text=True,env=e,cwd=cwd,check=True).stdout
ok=lambda c,msg: (print("  ok  ",msg) if c else (_ for _ in ()).throw(AssertionError(msg)))
print("1. odd-root geometry (E in {1,2,3})")
o=run("python3 audit_E.py",cwd="../oddlift")
ok("ok=True" in o and "tau_- outside intervals: 0" in o and "E counts {1:" in o,"E=3 regression exact; 80000 cell checks, 0 misses")
print("2. exact identity L*M = N (sympy)")
o=run('''python3 -c "
import sympy as sp
R0,r0,h,s,d,A,B,P=sp.symbols('R0 r0 h s d A B P')
Q=lambda x:(x**3-x)/6
g=d*h/P; r=r0+2*h*s/P; n=Q(r0)+h*R0; C=(g**3*A-g*B)/3
N=3*P**3*R0-d**3*A*h**2+d*P**2*B-3*P**2*s*r0**2-6*P*r0*h*s**2-4*h**2*s**3+P**2*s
print(sp.simplify(3*d*P**2*(n-C-Q(r))/g-N))"''')
ok(o.strip()=="0","3 d 4^i M - N == 0 identically")
print("3. the h = 2^60 miss")
o=run("python3 tailmiss.py")
ok("by scale [0, 1, 3, 6, 2, 1, 0, 0, 0], total 13; working 0" in o,"frozen menu: 13 standard-box shots, 0 working")
ok("i=0..12: 1 shots; working 0" in o,"REPORT18 extension: 1 shot, 0 working")
ok("[mixed scale d=3] i=0..12: box shots 8, extended-122 shots 0; working 0" in o,"REPORT19 d=3: 8 shots, 0 working")
ok("[mixed scale d=9] i=0..12: box shots 9, extended-122 shots 5; working 0" in o,"REPORT19 d=9: 14 shots, 0 working")
ok("i=9..30 standard-box shots: 0" in o,"no standard-box shot at dyadic scales 9..30")
print("4. certified family (geometry by exact intervals, residues by the identity)")
for args,dead in (("12 4 0 1/100000 1/100000",36),("16 4 0 1/10000000 1/10000000",36),("20 4 0 1/1000000000 1/1000000000",36)):
    o=run(f"python3 neighborhood.py {args}")
    ok(f"dead residue {dead}, ambiguous 0, ALIVE 0" in o, f"I,N,B3,dnu,dt = {args}: 0 ambiguous, 0 alive")
o=run("python3 classify.py")
ok("d=1 redundant: 12" in o and "d=1 norm (3,4,4): 1" in o,"frozen menu: 12 redundant scaled shots + (3,4,4) dead mod 4")
o=run("python3 reach.py")
ok(o.count("working 0")>=36 and "working 1" not in o and "NOT endpoint" not in o,"members at k = 60..258 (k == 6 mod 18): 36 in-window shots, 0 working, all > endpoint")
print("5. new scales")
o=run("python3 structural.py")
ok("0 violations" in o,"no template at a scale divisible by p is integral when n mod p not in Q(F_p) (random check; Lean template_not_integral)")
o=run("python3 dsplit.py 7")
ok("still certified holes 616 (0.2514)" in o,"menu + {5,7}: exactly 616/2450 = (28/50)(22/49) of F remains")
o=run("python3 bigmiss.py")
ok("WORKING 0" in o and "integral in-window 63" in o,"explicit k = 276 target escapes 30 scale factors (63 in-window shots, 0 working)")
if FULL:
    o=run("python3 eprime.py 5 7 11 13 17 19 23 29 31 37")
    exp={5:"20/50",7:"18/49",11:"220/605",13:"104/338",17:"408/1156",19:"114/361",23:"2034/5819",29:"4060/11774",31:"1550/4805",37:"888/2738"}
    for p,v in exp.items(): ok(f"p={p}:" in o and f"e_p = {v}" in o, f"e_{p} = {v}")
    tot={'hole':0,'repaired':0}
    for s in range(4):
        o=run(f"python3 e3.py {s} 4")
        dct=eval(o.splitlines()[0]); tot['hole']+=dct.get('hole',0); tot['repaired']+=dct.get('repaired',0)
        ok('ambiguous' not in dct, f"e3 shard {s}: no ambiguous subclass")
    ok(tot['hole']==216 and tot['repaired']==513,"d in {27,81}: exactly 216/729 = 8/27 of the 3-adic subclasses of F remain")
print("ALL CHECKS PASSED")
