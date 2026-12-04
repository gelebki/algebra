import itertools, numpy as np
def orth(d):
    vals=range(-d,d+1); rows=[r for r in itertools.product(vals,repeat=3) if sum(x*x for x in r)==d*d]
    out=[]
    for r1 in rows:
        for r2 in rows:
            if sum(a*b for a,b in zip(r1,r2)): continue
            for r3 in rows:
                if sum(a*b for a,b in zip(r1,r3)) or sum(a*b for a,b in zip(r2,r3)): continue
                out.append(np.array([r1,r2,r3]))
    return out
M3=orth(3); M5=orth(5); M9=orth(9)
print(len(M3),len(M5),len(M9))
rng=np.random.default_rng(1)
U=rng.normal(size=(60000,3)); U/=np.linalg.norm(U,axis=1)[:,None]
def bestnorm(mats,d,p):
    b=np.full(len(U),np.inf)
    for A in mats:
        if all((A@np.array(p))%d==0): b=np.minimum(b,np.abs(U@A.T/d).max(axis=1))
    return b
# all residue patterns mod 5 of v (nonzero v mod 5 up to sign/perm handled by brute force over all 125)
res5={}
for p in itertools.product(range(5),repeat=3):
    res5[p]=bestnorm(M5,5,p)
w5=min((1/b**2).min() for p,b in res5.items() if p!=(0,0,0))
print("denominator 5 alone: worst lambda over nonzero patterns mod 5 =",round(w5,4))
# combine with mod 3 patterns (count 2/3, m%3!=1) and mod 5 patterns: available = M3-compatible U M5-compatible U identity
pats3=[p for p in itertools.product(range(3),repeat=3) if sum(1 for x in p if x)%3!=1]
b3={p:bestnorm(M3,3,p) for p in pats3}
worst=10; wp=None
for p3,b in b3.items():
    for p5,c in res5.items():
        lam=(1/np.minimum(b,c)**2).min()
        if lam<worst: worst,wp=lam,(p3,p5)
print("denominators 3 and 5 combined (m%3!=1): worst lambda =",round(worst,4),"at patterns",wp)
b9=bestnorm(M9,9,(0,0,0))
print("all denominator-9 rotations on v = 0 mod 9:", round((1/b9**2).min(),4))
