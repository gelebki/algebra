"""4|n part: even branch (t = 0 mod 4) versus the two odd branches k = x + jD, x = 4u +- 1 (x in [0,D); u = 0 on the
minus branch lifts to x = D-1).  For each branch, within each p-bin, the exact covered count of the 4|n integers:
  even : weight per (t mod 1024 with t = 0 mod 4, S mod 1024) pair is uniform (theta-bin = D/TB consecutive t);
  odd  : u <-> v = n/4 bijection mod D/4 ((8u^3 +- 6u^2 + u)/3 permutes residues mod powers of 2); theta'-bin = D/(4TB)
         consecutive u (multiple of 1024 for i >= 14 + log2 TB); S'-block = g^2 consecutive integers.
Shifts mod 1024:  even U_j = j(12t^2-1)/3;  odd U'_j = j((3x^2-1)/2)/3,  x = 4u +- 1.
Geometry: even Q(k)/g^3 = (4/3) delta^3 z^3 (z = theta + j); odd Q(k)/g^3 = delta^3 z^3 / 6 (z = x/D + j);
the 1/g^2 corrections are positive and below the 1e-6 margin.  Sound combination: per p-bin take the max of the three
separately proved counts (disjoint parts), then sum."""
import sys, numpy as np
from fractions import Fraction as F
sys.argv=[sys.argv[0],'EXT144']
src=open('density2.py').read().split('num=0; boxes=0')[0]
exec(src)
def act_branch(p,p1,th,th1,coef):
    act=[]
    for d in range(D1,D2+1):
        rho3=F(8)**d if d>=0 else F(1,8**(-d))
        for fi,fr in enumerate(frames):
            lo=F(sum(x**3 for x in fr['c']),3)+EPS; hi=F(sum(x**3 for x in fr['c']),3)+fr['cap']-EPS
            for j in range(130):
                q0=coef*delta**3*(th+j)**3; q1=coef*delta**3*(th1+j)**3
                if q0>p1: break
                if (p-q1)/rho3>=lo and (p1-q0)/rho3<=hi: act.append((fi,d,j))
    return tuple(act)
xs={'plus':[(4*u+1)%4096 for u in range(1024)],'minus':[(4*u-1)%4096 for u in range(1024)]}
U1odd={b:np.array([(((3*x*x-1)//2)%MA*inv3)%MA for x in xs[b]],dtype=np.int64) for b in xs}
cache={}
def count(act,branch):
    key=(act,branch)
    if key in cache: return cache[key]
    if branch=='even': rows=np.arange(0,MA,4); U=U1[rows]
    else: rows=np.arange(MA); U=U1odd[branch]
    tot=0
    # group rows by U (identical rows)
    for uval in np.unique(U):
        mult=int((U==uval).sum()); row=np.zeros(MA,bool)
        for (fi,d,j) in act:
            fr=frames[fi]; h=1<<(d-D1)
            base=(j*int(uval)+(-h*sum(fr['c'])*inv3)%MA)%MA
            row|=np.roll(ALLOW[(fi,d)],base)
        tot+=mult*int(row.sum())
    cache[key]=(tot,len(rows)*MA); return cache[key]
PB_,TB_=4,16
p=F(50); res=[]
while p<400:
    fr_b={}
    for branch,coef in (('even',F(4,3)),('plus',F(1,6)),('minus',F(1,6))):
        num=0; den=0; th=F(0)
        while th<1:
            c,dn=count(act_branch(p,p+F(1,PB_),th,th+F(1,TB_),coef),branch); num+=c; den+=dn; th+=F(1,TB_)
        fr_b[branch]=F(num,den)
    res.append((p,fr_b)); p+=F(1,PB_)
ev=sum(r[1]['even'] for r in res)/len(res); mx=sum(max(r[1].values()) for r in res)/len(res)
pl=sum(r[1]['plus'] for r in res)/len(res); mi=sum(r[1]['minus'] for r in res)/len(res)
print(f'4|n part, grid p/4 theta/16: even {float(ev):.6f}, plus {float(pl):.6f}, minus {float(mi):.6f}, per-bin max {float(mx):.6f}')
print(f'exact per-bin-max fraction of the 4|n integers: {mx}')
wins={b:sum(1 for r in res if max(r[1],key=r[1].get)==b) for b in ('even','plus','minus')}
print('p-bins won by each branch:',wins)
import pickle; pickle.dump([(float(a),{k:(v.numerator,v.denominator) for k,v in b.items()}) for a,b in res],open('odd_bins.pkl','wb'))
