# Describe the joint state of an n and why every window option fails (exact local criteria).
import sys
from evaln import *
from locrep import locrep_form, vp
F=load(sys.argv[2] if len(sys.argv)>2 else 'forms.json')
n=int(sys.argv[1])
o=options(n,F,certified_only=False)
M=1
while 27**M<=8*n: M+=1
om=roots3(n,M+3)
print("n =",n)
bs=sorted(set(z[0] for z in o))
for b in range(1,M+1):
    r=3**b
    if r**3>48*n: break
    lam=n/r**3
    rho=[w%r for w in om]; U=[((w-x)//r)%81 for w,x in zip(om,rho)]
    oo=[z for z in o if z[0]==b]
    if not oo and lam>3e4: continue
    print("scale b=%d lambda=%.4f positions a=(%s) sigma=%d  U mod 81=%s  (q=%s)  window options=%d"%(b,lam,",".join("%.4f"%(x/r) for x in rho),sum(rho)//r,U,[u%3 for u in U],len(oo)))
    for z in oo:
        b_,f,j,w,K,ok=z
        why=[]
        for p in (2,3):
            if not locrep_form(f,K,p):
                a=[k for t,k in f] if all(t=='S' for t,k in f) else None
                Nn=K if a else 8*K+sum(k for t,k in f if t=='T')
                v=vp(Nn,p); u=Nn//p**v
                why.append("p=%d: v=%d unit%%%d=%d"%(p,v,8 if p==2 else 3,u%(8 if p==2 else 3)))
        print("    root %d y=%.3f F=%s K=%d -> %s"%(j,w/r,"+".join("%d%s"%(k,t) for t,k in f),K,"OK" if not why else "; ".join(why)))
