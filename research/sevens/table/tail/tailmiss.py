"""Deterministic exact check of the interior miss  h = 2^60  (REPORT24 §2)."""
from fractions import Fraction as Fr
from shots import *
k=60; h=1<<k
n=2069062014389201055262519777682414630002857223679751566
r0=1488277600439486316; R0=1318083594854942206765778343768321936
assert n==Q(r0)+h*R0 and r0%2==0 and 0<=r0<2*h and (Q(r0)-n)%h==0
print(f"n = {n}\nnu = {float(Fr(n,h**3)):.6f}, t = {float(Fr(r0,2*h)):.6f}, n mod 4 = {n%4} (no odd singleton: 4 !| n)")
rmax=int(round((6*n)**(1/3)))+2
while Q(rmax)>n: rmax-=1
def family(d,imax,ext=False):
    out=[]
    for i in range(imax+1):
        g=d*(h>>i); step=1<<(k-i+1)
        smin=-(r0//step); nu=Fr(n,h**3); t=Fr(r0,2*h)
        for row in ROWS:
            # geometric s-range (superset): M/g^2 = X - rho^3/6 + O(g^-2), X = 8^i nu/d^3 - A/3, rho = (2^(i+1) t + 2 s)/d,
            # and we need -1 <= M/g^2 <= 1.5 m^3 + 1
            X=8**i*nu/d**3-Fr(row['A'],3)
            if X<-1: continue
            rho_hi=(6*float(X+1))**(1/3)+1e-6; rho_lo=(6*max(0.0,float(X-Fr(3,2)*row['m']**3-1)))**(1/3)-1e-6
            s_lo=max(smin,int((rho_lo*d-float(2**(i+1)*t))//2)-1); s_hi=min((rmax-r0)//step,int((rho_hi*d-float(2**(i+1)*t))//2)+1)
            for s in range(s_lo,s_hi+1):
                r,integral,M=shot(n,k,r0,R0,d,i,row,s)
                if not integral: continue
                W=row['m']**3*g*g
                inbox = 0<=M<=W if row['t']!=(3,4,4) else 0<M<=W
                inext = ext and is122(row['t']) and W<M<=W*3//2
                if inbox or inext: out.append((i,row['name'],s,r,M,Fr(M,g*g),inbox,row['P'](M) if inbox else ext122(M,row['t'])))
    return out
# 1. frozen dyadic menu, i = 0..8
F=family(1,8)
cnt=[sum(1 for x in F if x[0]==i) for i in range(9)]
print(f"\n[frozen menu] d=1, i=0..8, 20 scaled rows + (3,4,4): standard-box shots by scale {cnt}, total {sum(cnt)}; working {sum(1 for x in F if x[7])}")
for x in F: print(f"   i={x[0]} {x[1]:>12} s={x[2]:>3} M/g^2={float(x[5]):9.5f} M mod 64={x[4]%64:2d} v2={v2(x[4])} M mod 9={x[4]%9} works={x[7]}")
# 2. REPORT18 reflection (extended (1,2,2) box) at d=1
E=[x for x in family(1,12,ext=True) if not x[6]]
print(f"\n[REPORT18 extension] (1,2,2)-type rows with m^3 g^2 < M <= 1.5 m^3 g^2, i=0..12: {len(E)} shots; working {sum(1 for x in E if x[7])}")
for x in E: print(f"   i={x[0]} {x[1]} s={x[2]} M/g^2={float(x[5]):.5f} M mod 4={x[4]%4} M mod 3={x[4]%3}")
# 3. REPORT19 mixed scales d = 3, 9 (exact integrality Q(r) == n - C mod g), all rows, i=0..12, plus extension
for d in (3,9):
    G=family(d,12,ext=True)
    nint=0
    print(f"\n[mixed scale d={d}] i=0..12: box shots {sum(1 for x in G if x[6])}, extended-122 shots {sum(1 for x in G if not x[6])}; working {sum(1 for x in G if x[7])}")
    for x in G: print(f"   i={x[0]} {x[1]:>12} s={x[2]:>4} M/g^2={float(x[5]):9.5f} M mod 64={x[4]%64:2d} M mod 9={x[4]%9} {'box' if x[6] else 'ext'} works={x[7]}")
# 4. deeper dyadic scales: how many standard-box shots at all at i = 9..30
D=family(1,30)
print(f"\n[deeper dyadic] i=9..30 standard-box shots: {sum(1 for x in D if x[0]>=9)}")
