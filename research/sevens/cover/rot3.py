# All integer 3x3 A with A A^T = 9I (rational rotations with denominator dividing 3).
import itertools, numpy as np
vals=range(-3,4)
rows=[r for r in itertools.product(vals,repeat=3) if sum(x*x for x in r)==9]
mats=[]
for r1 in rows:
    for r2 in rows:
        if sum(a*b for a,b in zip(r1,r2)): continue
        for r3 in rows:
            if sum(a*b for a,b in zip(r1,r3)) or sum(a*b for a,b in zip(r2,r3)): continue
            mats.append(np.array([r1,r2,r3]))
print(len(mats),"matrices A with AA^T=9I")
# residue patterns of v mod 3 (count of nonzero coords 0,2,3), up to signed permutation: representatives
pats={'(0,0,0)':(0,0,0),'(1,1,0)':(1,1,0),'(1,-1,0)':(1,2,0),'(1,1,1)':(1,1,1),'(1,1,-1)':(1,1,2)}
rng=np.random.default_rng(0)
U=rng.normal(size=(200000,3)); U/=np.linalg.norm(U,axis=1)[:,None]
for name,p in pats.items():
    comp=[A for A in mats if all((A@np.array(p))%3==0)]
    # for each direction: best ||A u/3||_inf over compatible A ; lambda(u)=1/best^2
    best=np.full(len(U),np.inf)
    for A in comp:
        best=np.minimum(best,np.abs(U@A.T/3).max(axis=1))
    lam=1/best**2
    print(f"pattern v mod 3 = {name}: {len(comp)} compatible matrices; worst-case lambda = min_u max_A 1/||Au/3||^2 = {lam.min():.4f}")
