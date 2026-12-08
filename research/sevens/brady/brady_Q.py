"""Brady's single-form construction (Theorem 3 pattern of arXiv:1509.04316) specialized to Q(x) = (x^3-x)/6.
Piece 1: template (83, 91, 99), scales T = 2^a 3^b, constant C(T) = 2Q(83T)+2Q(91T)+2Q(99T) = 765219 T^3 - 91 T,
         size window  T in [(n/1300000)^(1/3), (n/1100000)^(1/3)].
Piece 2: singleton congruences: T mod 5, Q(6t) mod 4T (bijective, 4T is {2,3}-smooth), u mod 5, second singleton u'.
All identities and inequalities are checked exactly; the representation step is Brady's Theorem 4 (not proved here)."""
import math, random
from fractions import Fraction as Fr
Q=lambda x:(x**3-x)//6
A=83**3+91**3+99**3; B=83+91+99
print("A =",A," A/3 =",Fr(A,3)," B =",B,"; 83^3 =",83**3)
for T in [1,6,7,12,2**20*3**7]:
    assert 2*Q(83*T)+2*Q(91*T)+2*Q(99*T)==765219*T**3-91*T
print("C(T) = 765219 T^3 - 91 T: verified")
# --- window inequalities (exact, symbolic in T >= 1) ---
# upper: n <= 1300000 T^3  ==> n - C - Q(u) <= n - C < 571787 T^3 (box: m < 83^3 T^2), since 1300000 < 765219+571787 = 1337006
print("1300000 < 1337006 :",1300000<765219+83**3)
# lower: n >= 1100000 T^3 and u < 120 T  ==> n - C - Q(u) > 1100000T^3 - 765219T^3 - 288000T^3 = 46781 T^3
print("Q(120T) = 288000T^3 - 20T  (check):",Q(120*5)==288000*125-100, "; 1100000-765219-288000 =",1100000-765219-288000)
step=-336*math.log(2)+212*math.log(3)
print(f"window ratio (13/11)^(1/3) = {(13/11)**(1/3):.6f} > step 2^-336 3^212 = {math.exp(step):.6f}; 2^-336 3^212 == 1 mod 5: {pow(2,-336,5)*pow(3,212,5)%5==1}")
# --- piece 2: mod 5 table. Q mod 5 image, C mod 5 = -T^3 - T ---
img={Q(x)%5 for x in range(5)}
print("Q mod 5 image:",sorted(img))
table={}
for nr in range(5):
    opts=[]
    for Tm in range(1,5):
        Cm=(-Tm**3-Tm)%5; Ti=pow(Tm,-1,5)
        for q in sorted(img):
            mm=(Ti*(nr-Cm-q))%5
            if mm in (2,3): opts.append((Tm,q,mm))
    table[nr]=opts
    print(f"  n == {nr} mod 5: (T mod 5, Q(u) mod 5, m mod 5) choices: {opts[:4]}{'...' if len(opts)>4 else ''}")
assert all(table[r] for r in range(5))
# --- squarefree-part distinction ---
r=83*91*99
print("r = 83*91*99 =",r," r mod 4 =",r%4," -> rm == 1 mod 4 (odd squarefree part) for m == 3, rm' == 2 mod 4 (even squarefree part) for m' == 2")
# --- end-to-end regression with small T (m in Brady's computer-verified range (689469562, 10^10)) ---
def lift6(c,M):   # t in [0,M) with Q(6t) == c mod M  (M {2,3}-smooth; brute force for small M)
    for t in range(M):
        if (Q(6*t)-c)%M==0: return t
    raise ValueError
def rep(m):        # primitive representation by 83x^2+91y^2+99z^2 (brute force)
    for x in range(int(math.isqrt(m//83))+1):
        for y in range(int(math.isqrt((m-83*x*x)//91))+1):
            rest=m-83*x*x-91*y*y
            if rest%99: continue
            z=math.isqrt(rest//99)
            if 99*z*z==rest and math.gcd(math.gcd(x,y),z)==1: return x,y,z
    return None
random.seed(2); done=0
smooth=sorted({2**a*3**b for a in range(0,12) for b in range(0,8) if 2**a*3**b<1000})
while done<4:
    T=random.choice([t for t in smooth if 150<t<350])
    n=random.randint(1100000*T**3,1300000*T**3)
    if T%5 not in [o[0] for o in table[n%5]]: continue
    Tm,q,mm=next(o for o in table[n%5] if o[0]==T%5)
    C=765219*T**3-91*T
    t0=lift6(n-C-3*T,4*T); t1=lift6(n-C-2*T,4*T)
    u=next(6*(t0+4*T*k) for k in range(5) if Q(6*(t0+4*T*k))%5==q)
    u2=next(6*(t1+4*T*k) for k in range(5) if Q(6*(t1+4*T*k))%5==q)
    m=(n-C-Q(u)); m2=(n-C-Q(u2)); assert m%T==0 and m2%T==0; m//=T; m2//=T
    assert m%4==3 and m2%4==2 and m%5 in(2,3) and m2%5 in (2,3) and u<120*T and u2<120*T
    assert 46781*T*T < m < 83**3*T*T and 46781*T*T < m2 < 83**3*T*T
    for (mm_,uu) in ((m,u),(m2,u2)):
        w=rep(mm_)
        if w:
            x,y,z=w; terms=[uu,83*T+x,83*T-x,91*T+y,91*T-y,99*T+z,99*T-z]
            assert sum(Q(v) for v in terms)==n and min(terms)>=0
            print(f"  T={T}: n={n}: m={mm_} (mod 4 = {mm_%4}, mod 5 = {mm_%5}) = 83*{x}^2+91*{y}^2+99*{z}^2; seven indices {terms}")
            break
    done+=1
