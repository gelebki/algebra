"""Exact windows of the ten-form construction (research/sevens/idea_B.md).
n = Q(w) + C_F(r) + r*F(vars), r = 3^b, w = smallest 3-adic root of Q(w) = n - C_F (mod r), w <= 2r-1.
T-piece k (odd): pair sum s = k r, R=(s-1)/2, Q(R+1+x)+Q(R-x) = (s^3-s)/24 + s T(x), needs 0<=x<=R.
S-piece j: R = j r, Q(R+e)+Q(R-e) = (R^3-R)/3 + R e^2, needs 0<=e<=R.
Every rep of K has admissible coords iff K < cap = min(k*T(R+1), j*(jr+1)^2).
Guaranteed interval: [C + Q(2r-1) + r(H+1), C + r(cap-1)]."""
from fractions import Fraction as Fr
def Q(x): return (x**3-x)//6
def T(x): return x*(x+1)//2
FORMS = {  # name: (T coeffs, S coeffs, largest observed exception)
 '5T+2S+2S':([5],[2,2],2748), '5T+2S+3S':([5],[2,3],6583), '7T+3S+4S':([7],[3,4],28577),
 '7T+4S+5S':([7],[4,5],15023), '7T+4S+6S':([7],[4,6],19214), '9T+11T+5S':([9,11],[5],78502),
 '11T+5S+7S':([11],[5,7],88516), '17T+8S+9S':([17],[8,9],1159182),
 '19T+8S+11S':([19],[8,11],1112664), '23T+11S+12S':([23],[11,12],1841698)}
def C(F,r):
    Ts,Ss=F[0],F[1]; c=0
    for k in Ts: s=k*r; assert (s**3-s)%24==0; c+=(s**3-s)//24
    for j in Ss: R=j*r; assert (R**3-R)%3==0; c+=(R**3-R)//3
    return c
def cap(F,r):
    cs=[k*T((k*r-1)//2+1) for k in F[0]]+[j*(j*r+1)**2 for j in F[1]]
    return min(cs)
def window(F,b,H):
    r=3**b; c=C(F,r)
    return (c+Q(2*r-1)+r*(H+1), c+r*(cap(F,r)-1))
def asym(F):
    g=Fr(sum(k**3 for k in F[0]),24)+Fr(sum(j**3 for j in F[1]),3)
    kap=min([Fr(k**3,8) for k in F[0]]+[Fr(j**3) for j in F[1]])
    return g, kap
if __name__=='__main__':
    for nm,F in FORMS.items():
        g,k=asym(F); print(f"{nm:12s} gamma={float(g):9.3f} kappa={float(k):8.3f} lam=[{float(g+Fr(4,3)):9.3f},{float(g+k):9.3f}] ratio={float((g+k)/(g+Fr(4,3))):.4f}")
