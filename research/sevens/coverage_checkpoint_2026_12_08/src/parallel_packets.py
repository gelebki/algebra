import re
from collections import Counter
import itertools
from fractions import Fraction as F
s=__import__('pathlib').Path(__file__).with_name('wide.cpp').read_text().split('static const int raw[][4]={')[1].split('};')[0]
forms=[tuple(map(int,m)) for m in re.findall(r'\{(\d+),(\d+),(\d+),(\d+)\}',s)]
def vals(a,p,N):
    out=set()
    for i,ai in enumerate(a):
        if ai%p==0:
            ai0=ai;v=1
            while ai0%p==0:ai0//=p;v*=p
        else:v=1
        m=v*(8 if p==2 else p)
        if m>N:continue
        sq=[set(c*x*x%m for x in range(m) if j!=i or x%p) for j,c in enumerate(a)]
        yes={(x+y+z)%m for x in sq[0] for y in sq[1] for z in sq[2]}
        scale=1
        while m*scale<=N:
            for t in yes:out.update(range(t*scale,N,m*scale))
            scale*=p*p
    return out
D=[]
for ident,*a in forms:
    A=sum(x**3 for x in a);B=sum(a);cap=min(a)**3
    vals2=vals(a,2,64)
    vals5=vals(a,5,5) if any(x%5==0 for x in a) else set(range(5))
    v3=vals(a,3,9)
    D.append((ident,a,A,B,cap,vals2,v3,vals5))
cuts=sorted({F(row[2],3)+off for row in D for off in (0,row[4])})
considered=0
for L,U in zip(cuts,cuts[1:]):
    elig=[f for f in D if F(f[2],3)<=L and U<=F(f[2],3)+f[4]]
    if not elig:continue
    M2=0
    for _,a,A,B,cap,v2,v3,v5 in elig:
        for t in range(64):
            if (t+B*43)%64 in v2:M2|=1<<t
    if M2!=(1<<64)-1:continue
    considered+=1
    fails=0
    for k in range(0,12):
        p3=pow(2,k,27);p5=pow(2,k,5)
        for t3,t5 in itertools.product(range(9),range(5)):
            cover=0
            for _,a,A,B,cap,v2,v3,v5 in elig:
                C3=((A*p3*p3-B)//3)%9
                C5=((A*p5*p5-B)*2)%5
                if (t3-C3)%9 not in v3 or (t5-C5)%5 not in v5:continue
                for t2 in range(64):
                    if (t2+B*43)%64 in v2:cover|=1<<t2
            if cover!=(1<<64)-1:fails+=1
    print(str(L),str(U),[r[1] for r in elig],fails)
print('binary-complete elementary spans',considered)
