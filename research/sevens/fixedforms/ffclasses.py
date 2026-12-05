"""Primitive forms of the fixed family F_v = <20+v, 20, 20-v> (v=0..19) and the classes reached by
odd p-neighbours (p not dividing det) with PARI isometry tests (tenform/classes.py). Not mass-certified:
the count is the number of classes in the union of the spinor genera reached."""
import sys, math
sys.path.insert(0,'/home/user/algebra/research/sevens/tenform')
from classes import classify
for v in range(20):
    a,b,c=20+v,20,20-v; g=math.gcd(a,math.gcd(b,c)); P=(a//g,b//g,c//g); det=P[0]*P[1]*P[2]
    ps=tuple(p for p in (3,7,11,13,17,19,23,29,31) if det%p)[:3]
    reps,auts,s,edges=classify([[P[0],0,0],[0,P[1],0],[0,0,P[2]]],primes=ps)
    print(f'v={v:2d} content {g:2d} primitive {P} det {det}: classes reached {len(reps)}  sum1/|O| {s}',flush=True)
