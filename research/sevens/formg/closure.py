"""Close individual surviving states of the candidate interval p in [127.5,128), n = 1 (mod 4).
State = (box, t mod 1024, S mod 1024).  closed(state) iff for every child of a recursive halving of the box (children
cover the parent, half-open) and every lift (t mod 1024*L, S mod 1024*L; L = 2^E [precision] or 2^E*15 [stage 2,
with i-type i mod 4]) some triple has its window on the whole child AND passes the class-mode residue test
(divisibility by H, forced class mod K, Legendre class decided safe mod lcm(K, 2^(6+E))) on representatives of the lift.
Stage 1: model menu (dyadic d in [-2,2], K in {1,64}, (1,4,4) cap 3).  Stage 2: all raw frames, d in [-2,1], b in {0,1} (H must be a multiple of the root precision D = g/4).
Window margin: correction <= (delta*z/(3 rho^3) + sum c/(3 rho^2))/g^2 < 1e-6 for i >= 20 with rho >= 1/8, sum c <= 40."""
import sys, random, numpy as np
from fractions import Fraction as F
from math import gcd
from rules2 import load_raw, Q, R0
from rulecert import safe_class, v2
EPS=F(1,10**6); delta=F(1,4)
def lcm(a,b): return a*b//gcd(a,b)
RAW=load_raw()
def menu(stage):
    fr=[dict(c=r['c'],lam=r['lam'],K=r['K'],forced=r['forced'],f=r['f'],cap=r['cmin']**3,name=r['name']) for r in RAW
        if stage==2 or r['K'] in (1,64)]
    fr.append(dict(c=(1,4,4),lam=1,K=4,forced={0},f=1,cap=3,name='(1,4,4) cap3'))
    sc=[(d,0) for d in range(-2,3)] if stage==1 else [(d,b) for d in range(-2,2) for b in (0,1)]
    return fr,sc
def active(p,p1,th,th1,fr,sc):
    act=[]
    for (d,b) in sc:
        rho3=(F(2)**d*3**b)**3
        for fi,f in enumerate(fr):
            lo=F(sum(x**3 for x in f['c']),3)+EPS; hi=F(sum(x**3 for x in f['c']),3)+f['cap']-EPS
            for j in range(64):
                q0=F(4,3)*delta**3*(th+j)**3; q1=F(4,3)*delta**3*(th1+j)**3
                if q0>p1: break
                if (p-q1)/rho3>=lo and (p1-q0)/rho3<=hi: act.append((fi,d,b,j))
    return act
def allowed_S(f,d,b,j,t,I,E):
    """set of S mod (hH*M') passing the class test for actual representative t at scale i=I."""
    D=1<<(I-2); H=(1<<(I+d))*3**b; Mp=lcm(f['K'],1<<(6+E))
    U=(Q(2*(t+j*D))-Q(2*t))//D; R=R0(f['c'],H)
    # need D*(S-U) - R = H*m  ->  S = U + (R + H*m)/D ; H/D = h integer
    assert H%D==0 and R%D==0
    h=H//D; base=U+R//D; mod=h*Mp
    am=[m0 for m0 in range(Mp) if (f['lam']*m0)%f['K'] in f['forced'] and safe_class(f['f']*m0,v2(f['f']*Mp))]
    return mod,{(base+h*m0)%mod for m0 in am}
def closed(state,stage,E,depth):
    (p,p1,th,th1),tr,sr=state
    fr,sc=menu(stage)
    L=(1<<E)*(15 if stage==2 else 1); types=[40,41,42,43] if stage==2 else [40]
    lifts_t=[tr+1024*a for a in range(L)]; lifts_S=[sr+1024*a for a in range(L)]
    def box_ok(p,p1,th,th1,dep):
        act=active(p,p1,th,th1,fr,sc)
        ok=True
        for I in types:
            for t in lifts_t:
                sets=[allowed_S(fr[fi],d,b,j,t,I,E) for (fi,d,b,j) in act]
                for S in lifts_S:
                    if not any(S%mod in st for mod,st in sets): ok=False; break
                if not ok: break
            if not ok: break
        if ok: return (1,0)
        if dep==0: return (0,1)
        pm=(p+p1)/2; tm=(th+th1)/2
        res=[box_ok(a,b_,c,d_,dep-1) for a,b_ in ((p,pm),(pm,p1)) for c,d_ in ((th,tm),(tm,th1))]
        return (sum(r[0] for r in res),sum(r[1] for r in res))
    return box_ok(p,p1,th,th1,depth)
