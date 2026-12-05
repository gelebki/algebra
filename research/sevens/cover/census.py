from intervals import *
import random, sys, time
a=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(int(sys.argv[3])); H=2**a
cnt={d:0 for d in range(4)}; meas={d:0.0 for d in range(4)}; ex={d:[] for d in range(4)}; t0=time.time()
for it in range(N):
    n=random.randrange(512*H**3,4096*H**3); n-=n%4
    for d in range(4):
        dI,pI,log,L=cover_class(n,H,d)
        g=gaps(dI,n,L,H)
        if not g: break
        cnt[d]+=1; meas[d]+=sum(y-x for x,y,_ in g)
        ex[d].append((n,[(round(x,2),round(y,2)) for x,y,_ in g]))
print(f"a={a} N={N} classes ({time.time()-t0:.0f}s): classes with definite gap at depth d: {cnt}; total t-length of gaps: { {d:round(v,2) for d,v in meas.items()} }")
for d in range(4):
    for e in ex[d][:3]: print(f"  depth {d} gap example: class of n={e[0]} gaps {e[1]}")
