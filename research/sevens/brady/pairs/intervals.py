"""For fixed (T, a): the exact interval of m0 and the failure set as an intersection of two translates of the
exceptional set E (eligible m not represented by F = 83x^2+91y^2+99z^2).
   I(T,a) = [ceil((1054000T^3 - C - Q(6a))/T), floor((1336000T^3 - C - Q(6a))/T)],  C = 765219T^3 - 91T,
   d_j(a,T) = 5j - 540a^2 j - 2700aT j^2 - 4500T^2 j^3,
   for m0 == c (mod 4), m0 == 2,3 (mod 5): j2 = (2-c) mod 4, j3 = (3-c) mod 4, and
   the pair fails  <=>  m0 in (E - d_{j2}) cap (E - d_{j3}).
Also prints the scales at the join N* = 4962545917459763548345479408217967022324565755 + 1."""
import math
Q=lambda x:(x**3-x)//6
d=lambda a,T,j:5*j-540*a*a*j-2700*a*T*j*j-4500*T*T*j**3
def interval(T,a):
    C=765219*T**3-91*T; lo=-((-(1054000*T**3-C-Q(6*a)))//T); hi=(1336000*T**3-C-Q(6*a))//T
    return lo,hi
for c in range(4):
    print(f"m0 == {c} mod 4: pair = (m_{(2-c)%4}, m_{(3-c)%4});  fails iff m0 in (E - d_{(2-c)%4}) cap (E - d_{(3-c)%4})")
Nstar=4962545917459763548345479408217967022324565755+1
Ts=[2**p*3**q for p in range(120) for q in range(80) if 1054000*(2**p*3**q)**3<=Nstar*1.3 and 1336000*(2**p*3**q)**3>=Nstar]
for T in sorted(Ts)[:3]:
    lo,hi=interval(T,0); lo4,hi4=interval(T,5*T-1)
    print(f"join scale T = {T} (log T = {math.log(T):.3f}): I(T,0) = [{lo}, {hi}] (log {math.log(lo):.2f}..{math.log(hi):.2f}); I(T,5T-1) log range {math.log(lo4):.2f}..{math.log(hi4):.2f}")
    print(f"   member log m range over j: {math.log(781*T*T):.2f} .. {math.log(571787*T*T):.2f}")
