"""Exact witness for the first definite residual subclass: k == 1 mod 18, r0 == 88 mod 1728, R0 == 150 mod 288
(R0 == 6 mod 144, t odd).  Checks: in the frozen REPORT17 hole, in the subcell, and every shot of the union fails
(exact criteria on the actual quotients); also the REPORT17 table shots (i <= 3, all lifts, all rows)."""
import sys
from fractions import Fraction as Fr
sys.path.insert(0,'.')
from rows import rows, Q3
Q=lambda x:(x**3-x)//6
for k in (37,55):
    h=2**k; r0=h//64; r0+=(88-r0)%1728
    base=Fr(17,16)*h*h-Fr(Q(r0),h); R0=round(base); R0+=(150-R0)%288
    n=Q(r0)+h*R0
    inhole=abs(Fr(n,h**3)-Fr(17,16))<=Fr(1,409600) and abs(Fr(r0,2*h)-Fr(1,128))<=Fr(1,1440000)
    H=h//2; M122=(n-Q(r0+h))//H-(17*H*H-5)//3
    print(f"k={k}: n = {n}\n   r0 = {r0}, R0 mod 288 = {R0%288}, in hole: {inhole}, R0 mod 8 = {R0%8}, M122 mod 3 = {M122%3}")
    def crit344(M):
        if M<=0 or M%4 in (1,2): return False
        while M%9==0: M//=9
        return M%9!=6
    g=h//4; works=[]
    for j in (1,2):
        r=r0+2*g*j; M=(n-Q(r)-(2*Q(3*g)+4*Q(4*g)))//g
        works.append(crit344(M) and 0<M<=27*g*g); print(f"   (3,4,4) j={j}: M mod 4 = {M%4}, M mod 9 = {M%9}: works {works[-1]}")
    SH=[(9,4,17,5,ss,'122') for ss in range(6)]+[(9,4,10,4,10,'112'),(9,4,10,4,11,'112'),(9,4,3,3,13,'111'),(3,2,3,3,3,'111'),(3,4,66,6,14,'114')]
    for (dd,ii,AA,BB,ss,kind) in SH:
        gg=dd*2**(k-ii); C=(gg**3*AA-gg*BB)//3; r=r0+2**(k-ii+1)*ss; X=n-C-Q(r)
        if X%gg: works.append(False); continue
        M=X//gg; ok=0<=M<=gg*gg and (Q3(2*M) if kind=='112' else (Q3(M) and M%8!=3) if kind=='114' else Q3(M))
        works.append(ok); v=(M&-M).bit_length()-1
        print(f"   integral shot d={dd} i={ii} {kind} s={ss}: v2(M) = {v}, odd part mod 8 = {(M>>v)%8}: works {ok}")
    wins=0
    for i in range(4):
        hi=h>>i; ri=r0%(2*hi); j=0
        while True:
            r=ri+2*hi*j
            if Q(r)>n: break
            Rr=(n-Q(r))//hi
            for row in rows(3):
                Mx=Rr-(hi*hi*row['A']-row['B'])//3
                if 0<=Mx<=row['m']**3*hi*hi and row['P'](Mx): wins+=1
            j+=1
    print(f"   any union shot works: {any(works)};  REPORT17 table shots that work: {wins}")
