"""Piece 1 with the widest exact window: n in [ (1053219 + delta) T^3 , 1337006 T^3 - 91 T ) with u < 120T.
Lower edge: n - C - Q(u) > (n - 1053219 T^3) + 111 T  so  m > (n/T^3 - 1053219) T^2;  we use the window
T in [(n/1336000)^(1/3), (n/1054000)^(1/3)]  (then m >= 781 T^2 and m < 83^3 T^2).  Exact gap search for 2^a 3^b."""
import math
from fractions import Fraction as Fr
print("checks: 1336000 < 1337006:",1336000<1337006,"; 1054000-1053219 =",1054000-1053219)
w=math.log(Fr(1336000,1054000))/3
print(f"window log-width = {w:.5f}")
allowed={0:[1,2,3,4],1:[1,2,3,4],2:[1,2,3],3:[2,3,4],4:[1,2,3,4]}
pts={c:[] for c in range(1,5)}
for a in range(0,400):
    for b in range(0,260):
        lg=a*math.log(2)+b*math.log(3)
        if lg>200: break
        pts[pow(2,a,5)*pow(3,b,5)%5].append(lg)
worst=0
for nr,cls in allowed.items():
    L=sorted(x for c in cls for x in pts[c])
    bad=[L[i] for i in range(len(L)-1) if L[i+1]-L[i]>=w and L[i]<190]
    lastbad=max(bad); worst=max(worst,lastbad)
    print(f"  n == {nr} mod 5: last log T with an uncovered window: {lastbad:.3f}")
Nstar=4962545917459763548345479408217967022324565755+1
Tlo=(Nstar/1336000)**(1/3)
print(f"at N*: log T >= {math.log(Tlo):.3f};  pieces 1-2 alone are uniform for log T > {worst:.3f}, i.e. log n > {math.log(1336000)+3*worst:.2f}")
print(f"m-threshold implied at N* with this window: m >= 781 T^2 -> log m >= {math.log(781)+2*math.log(Tlo):.2f}")
