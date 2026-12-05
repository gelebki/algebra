from intervals import *
import random, sys, time
a=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(int(sys.argv[3])); H=2**a
res={d:[0,0.0] for d in range(4)}; bad=[]; t0=time.time()
for it in range(N):
    n=random.randrange(512*H**3,4096*H**3); n-=n%4
    for d in range(4):
        dI,pI,log,L=cover_class(n,H,d)
        g=gaps(dI,n,L,H)
        if g:
            res[d][0]+=1; res[d][1]+=sum(y-x for x,y,_ in g)
            if d==3: bad.append((n,g))
print(f"a={a}: {N} random classes (n=0 mod 4); classes with a definite gap / total gap length in t:",{d:(v[0],round(v[1],2)) for d,v in res.items()}, f"{time.time()-t0:.0f}s")
for n,g in bad[:5]: print("  depth-3 gap: class of",n,"gaps",[(round(x,3),round(y,3)) for x,y,_ in g])
