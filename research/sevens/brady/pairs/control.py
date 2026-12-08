"""Negative control: Brady's exception 689469562 (2 mod 4, 2 mod 5). (1) verify it is not represented by
83x^2+91y^2+99z^2 (ordinary); (2) list every valid (T, a, j) making it a pair member, with the partner's status."""
import math
Q=lambda x:(x**3-x)//6
F=lambda x,y,z:83*x*x+91*y*y+99*z*z
def rep(m):
    for x in range(math.isqrt(m//83)+1):
        r1=m-83*x*x
        for y in range(math.isqrt(r1//91)+1):
            r=r1-91*y*y
            if r%99==0:
                z=math.isqrt(r//99)
                if z*z==r//99: return (x,y,z)
    return None
e=689469562
print("689469562 represented?",rep(e))
d=lambda a,T,j:5*j-540*a*a*j-2700*a*T*j*j-4500*T*T*j**3
Ts=sorted({2**p*3**q for p in range(14) for q in range(9) if 2**p*3**q<=8192})
found=[]
for T in Ts:
    if not (781*T*T<e<571787*T*T): continue
    C=765219*T**3-91*T
    for a in range(5*T):
        for j in range(4):
            m0=e-d(a,T,j)
            if m0%5 not in (2,3): continue
            n=C+Q(6*a)+T*m0
            if not (1054000*T**3<=n<=1336000*T**3): continue
            j2=(2-m0)%4; j3=(3-m0)%4
            if j not in (j2,j3): continue
            k=j3 if j==j2 else j2; p=m0+d(a,T,k)
            w=rep(p); found.append((T,a,j,n,k,p,w))
print(f"valid pairs containing 689469562: {len(found)}")
for (T,a,j,n,k,p,w) in found:
    print(f"  T={T} a={a} j={j} n={n}: partner m_{k} = {p} ({p%4} mod 4, {p%5} mod 5): {'represented '+str(w)+' F='+str(F(*w)) if w else 'NOT represented'}")
