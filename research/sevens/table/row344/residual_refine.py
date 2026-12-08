"""Refine the residual class (k == 1 mod 18, R0 == 6 mod 144, r0 == 16 mod 1728) 2-adically for the only undetermined
shot, d=3 i=4 row (1,1,4) s=14:  M(t) for R0 = 6 + 144 t is linear in t:  M(t) = M(0) + 768 t * (exact step below).
Find t mod 2^e such that M(t) = 4^a (8b+7) for every member of the subclass (definite failure), then build an exact
witness n and check every shot of the union directly."""
from fractions import Fraction as Fr
Q=lambda x:(x**3-x)//6
def Nval(R0,r0,h,d,i,A,B,s): return 3*8**i*R0-d**3*A*h*h+d*4**i*B-3*4**i*s*r0*r0-3*2**(i+1)*r0*h*s*s-4*h*h*s**3+4**i*s
d,i,A,B,s=3,4,66,6,14; L=3*d*4**i; k=37
odd=3*d; hstar=next(x for x in range(0,2**60*odd,2**60) if (x-pow(2,k,odd))%odd==0)
def M_of(t,E):   # M mod 2^E for R0 = 6 + 144 t (valid for k large: h-terms vanish mod 2^E*L since h* == 0 mod 2^60)
    N=Nval(6+144*t,16,hstar,d,i,A,B,s); assert N%L==0; return (N//L)%(2**E)
step=(M_of(1,40)-M_of(0,40))%(2**40)
print("M(0) mod 2^12 =",M_of(0,12),"; step M(t+1)-M(t) mod 2^40 =",step,"(v2 =",(step&-step).bit_length()-1,")")
# find smallest e and t mod 2^e with M == 4^a(8b+7) determined: need v2(M) = 2a fixed and (M/4^a) mod 8 = 7
E=30
for e in range(0,12):
    found=None
    for t in range(2**e):
        vals={M_of(t+2**e*u,E) for u in range(4)}
        def status(m):
            if m==0: return None
            v=(m&-m).bit_length()-1
            if v+3>E: return None
            return 'fail' if (v%2==0 and (m>>v)%8==7) else 'pass'
        st={status(m) for m in vals}
        if st=={'fail'}: found=t; break
    if found is not None:
        print(f"definite failing subclass: t == {found} mod 2^{e}, i.e. R0 == {6+144*found} mod {144*2**e}; M mod 2^20 sample {[M_of(found+2**e*u,20) for u in range(3)]}")
        break
if found is None:
    print("no failing subclass up to t mod 2^11: M(t) = 2^6 (53 + 12 t) has v2 = 6 for every t and odd part == 5 or 1 mod 8,")
    print("so the (1,1,4) shot passes on the WHOLE class R0 == 6 mod 144 (k == 1 mod 18, r0 == 16 mod 1728).")
    raise SystemExit
R0mod=144*2**e; R0cls=6+144*found
h=2**k; r0=h//64; r0+=(16-r0)%1728
base=Fr(17,16)*h*h-Fr(Q(r0),h); R0=round(base); R0+=(R0cls-R0)%R0mod
n=Q(r0)+h*R0
inhole=abs(Fr(n,h**3)-Fr(17,16))<=Fr(1,409600) and abs(Fr(r0,2*h)-Fr(1,128))<=Fr(1,1440000)
H=h//2; M122=(n-Q(r0+h))//H-(17*H*H-5)//3
print(f"witness: k={k}, r0={r0}, R0={R0} (== {R0%R0mod} mod {R0mod}), n = {n}; in hole {inhole}; R0 mod 8 = {R0%8}; M122 mod 3 = {M122%3}")
def crit344(M):
    if M<=0 or M%4 in (1,2): return False
    while M%9==0: M//=9
    return M%9!=6
def Q3(M):
    if M<0: return False
    if M==0: return True
    while M%4==0: M//=4
    return M%8!=7
g=h//4; allfail=True
for j in (1,2):
    r=r0+2*g*j; M=(n-Q(r)-(2*Q(3*g)+4*Q(4*g)))//g; ok=crit344(M) and 0<M<=27*g*g; allfail&=not ok
    print(f"   (3,4,4) j={j}: mod 9 = {M%9}: works {ok}")
SH=[(9,4,17,5,ss,'122') for ss in range(6)]+[(9,4,10,4,10,'112'),(9,4,10,4,11,'112'),(9,4,3,3,13,'111'),(3,2,3,3,3,'111'),(3,4,66,6,14,'114')]
for (dd,ii,AA,BB,ss,kind) in SH:
    gg=dd*2**(k-ii); C=(gg**3*AA-gg*BB)//3; r=r0+2**(k-ii+1)*ss; X=n-C-Q(r)
    if X%gg: continue
    M=X//gg; ok=0<=M<=gg*gg and (Q3(2*M) if kind=='112' else (Q3(M) and M%8!=3) if kind=='114' else Q3(M))
    allfail&=not ok
    print(f"   integral shot d={dd} i={ii} {kind} s={ss}: M/g^2 = {float(Fr(M,gg*gg)):.4f}, v2(M) = {(M&-M).bit_length()-1}, odd part mod 8 = {(M>>((M&-M).bit_length()-1))%8}: works {ok}")
print("every shot of the union fails on the witness:",allfail)
