from intervals import *
import random, sys
H=2**30
cls=[2784041027784245409005998191256,2137837048427698181359836785788,2322511574155623163303712195048,2530336182466278671363970021160,
     1495557288689941120333429617856,4423168485893349421613950268812,3590214053670886865413969125716,1991106995714486256110338887428]
L1=('A','B','L122','L112'); L2=L1+('O112',)
for n in cls:
    row=[]
    for d in range(4):
        r=[]
        for lem in (L1,L2):
            dI,pI,log,L=cover_class(n,H,d,lemmas=lem); g=gaps(dI,n,L,H); r.append(round(sum(y-x for x,y,_ in g),2))
        row.append(f"d{d}: {r[0]}->{r[1]}")
    print("class",n,"gap length with proved lemmas -> plus conjectural O112:","  ".join(row))
# census at depth 0 with L1 vs L2
random.seed(77); c1=c2=0; N=int(sys.argv[1]) if len(sys.argv)>1 else 20000
for _ in range(N):
    n=random.randrange(512*H**3,4096*H**3); n-=n%4
    for lem,ctr in ((L1,1),(L2,2)):
        dI,pI,log,L=cover_class(n,H,0,lemmas=lem)
        if gaps(dI,n,L,H):
            if ctr==1: c1+=1
            else: c2+=1
print(f"depth-0 census ({N} classes): classes with gaps: proved lemmas {c1}; plus O112 {c2}")
