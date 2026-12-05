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
M5=orth(5)
rng=np.random.default_rng(3); U=rng.normal(size=(60000,3)); U/=np.linalg.norm(U,axis=1)[:,None]
worst={}
for p in itertools.product(range(5),repeat=3):
    if p==(0,0,0): continue
    b=np.abs(U).max(axis=1)          # identity
    for A in M5:
        if all((A@np.array(p))%5==0): b=np.minimum(b,np.abs(U@A.T/5).max(axis=1))
    lam=(1/b**2).min(); c=sum(x*x for x in p)%5
    worst[c]=min(worst.get(c,9),lam)
print("denominator-5 rotations: worst guaranteed lambda by m mod 5 (v not = 0 mod 5):",{k:round(v,4) for k,v in sorted(worst.items())})
