"""First residual class for k == 1 mod 3: k == 1 mod 18, R0 == 6 mod 144, r0 == 16 mod 1728.
(1) failure mode of every shot on the WHOLE class (non-integral / definitely bad class mod 64 / undetermined);
(2) exact witness n in the frozen hole at k = 37, checked directly with the exact criteria on the actual quotients."""
import sys
from fractions import Fraction as Fr
exec(open('union.py').read().split("tot=Counter()")[0])
kk=1; R0c=6; r0c=16; k=kk+36
g27=pow(2,k-2,27)
print("(3,4,4): (M1, M2) mod 9 on the class:",[m344(R0c%9,r0c%27,g27,j,9) for j in (1,2)],"-> both == 6: definite failure (M = 9^0 (9t+6))")
for sh in SHOTS:
    d,i,A,B,s,kind=sh; L=3*d*4**i; odd=3*d
    hstar=next(x for x in range(0,2**40*odd,2**40) if (x-pow(2,k,odd))%odd==0)
    N=Nval(R0c,r0c,hstar,d,i,A,B,s)%(64*L)
    if N%L: mode="non-integral (congruence)"
    else:
        c=(N//L)%64; cc=crit_class(c,kind); mode=f"M == {c} mod 64: "+("passes" if cc else ("UNDETERMINED (v2 >= 4)" if cc is None else "definitely fails"))
    print(f"   shot d={d} i={i} row {kind} s={s}: {mode}")
# (2) witness
Q=lambda x:(x**3-x)//6
h=2**k; r0=h//64; r0+= (r0c-r0)%1728
base=Fr(17,16)*h*h-Fr(Q(r0),h); R0=round(base); R0+=(R0c-R0)%144
n=Q(r0)+h*R0
inhole=abs(Fr(n,h**3)-Fr(17,16))<=Fr(1,409600) and abs(Fr(r0,2*h)-Fr(1,128))<=Fr(1,1440000)
H=h//2; M122=(n-Q(r0+h))//H-(17*H*H-5)//3
print(f"\nwitness: k={k}, r0={r0}, R0 == {R0%144} mod 144, n = {n}\n   in frozen hole: {inhole}; R0 mod 8 = {R0%8}; M122 mod 3 = {M122%3} (subcell)")
def crit344(M):
    if M<=0 or M%4 in (1,2): return False
    while M%9==0: M//=9
    return M%9!=6
g=h//4
for j in (1,2):
    r=r0+2*g*j; X=n-Q(r)-(2*Q(3*g)+4*Q(4*g)); M=X//g
    print(f"   (3,4,4) j={j}: M = {M}, M/g^2 = {float(Fr(M,g*g)):.4f}, mod 4 = {M%4}, mod 9 = {M%9}, criterion: {crit344(M)}")
def Q3(M):
    if M<0: return False
    if M==0: return True
    while M%4==0: M//=4
    return M%8!=7
for (d,i,A,B,s,kind) in SHOTS:
    gg=d*2**(k-i); C=(gg**3*A-gg*B)//3; r=r0+2**(k-i+1)*s; X=n-C-Q(r)
    if X%gg: print(f"   d={d} i={i} {kind} s={s}: not integral"); continue
    M=X//gg; m=1
    ok = 0<=M<=m**3*gg*gg and (Q3(2*M) if kind=='112' else (Q3(M) and M%8!=3) if kind=='114' else Q3(M))
    print(f"   d={d} i={i} {kind} s={s}: M/g^2 = {float(Fr(M,gg*gg)):.4f}, M mod 64 = {M%64}, works: {ok}")
