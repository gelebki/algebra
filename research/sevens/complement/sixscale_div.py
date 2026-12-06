import random, sys
from sympy import factorint, divisors
from pilot import ALL
ALL=dict(ALL); ALL['R445_12']=((4,4,5),lambda m,H:m<=64*H*H,lambda m:m%12==1 and m>1)
def icbrt(x):
    y=int(round(x**(1/3)));
    while y**3>x: y-=1
    while (y+1)**3<=x: y+=1
    return y
def covered(r,c0,a,s):
    fs=factorint(s); fs[2]=fs.get(2,0)+a; 
    for p,e in factorint(3*c0).items(): fs[p]=fs.get(p,0)+e
    # divisors of 3r from merged factorization
    divs=[1]
    for p,e in fs.items(): divs=[d*p**k for d in divs for k in range(e+1)]
    divs.sort()
    import bisect
    for nm,(c,cap,P) in ALL.items():
        S3=sum(x**3 for x in c); S1=sum(c)
        # window: S3 H^3 - S1 H <= 3r <= S3 H^3 + 3 capc H^3 ... use H range from cap test with generous cap 64
        lo=icbrt(3*r//(S3+3*64)); hi=icbrt(3*r//S3)+1
        for H in divs[bisect.bisect_left(divs,lo):bisect.bisect_right(divs,hi)]:
            num=3*r+S1*H-S3*H**3
            if num<0 or num%(3*H): continue
            m=num//(3*H)
            if cap(m,H) and P(m): return (nm,H)
    return None
a=21; N=int(sys.argv[1]); rng=random.Random(7)
for c0 in (64,81):
    D=c0*2**a; hit=0
    for _ in range(N):
        s=rng.randrange(375*D*D//2+1,375*D*D+1)
        if covered(D*s,c0,a,s): hit+=1
    print(c0,f'covered with all divisor scales: {hit}/{N}')
