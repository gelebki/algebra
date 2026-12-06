from sympy import primerange
from fractions import Fraction as F
def bound(M,t,L,U):
    A=t*L*(M-U); C=M*t*L*(U+(t-1)*L)+U*U*(t*L+t*(t-1)*L*L)
    return A,C
# narrow
B=32768; t=800; L=5*B//8; U=21*B//4
ps=list(primerange(-(-19*B//4),21*B//4+1)); print('narrow primes in [19B/4,21B/4]:',len(ps), ps[0], ps[-1])
for i in (18,27):
    D=2**i; E=D//B; N=18*D**3-5*D+1; M=N//(8*E)
    A,C=bound(M,t,L,U); cnt=8*E*F(A*A,C)
    print(i,'M',M,'lower bound',float(cnt/N*100))
# threshold for 100A^2 >= 99 C (M+1)
def thr(t,L,U):
    lo,hi=U+1,10**20
    while lo<hi:
        mid=(lo+hi)//2; A,C=bound(mid,t,L,U)
        if 100*A*A>=99*C*(mid+1): hi=mid
        else: lo=mid+1
    return lo
print('narrow threshold M0',thr(t,L,U))
# broad
T=65536; Bs=[]
for a in range(50,400):
    B=0
    b=8
    while 192*(b+8)**3<=a*T**3: b+=8
    B=b; assert 192*B**3<=a*T**3 and (a+1)*T**3<=206*B**3, a
    Bs.append(B)
print('broad B range',min(Bs),max(Bs))
allp=list(primerange(19*min(Bs)//4,21*max(Bs)//4+2))
import bisect
mins=10**9; worst=None
for a,B in zip(range(50,400),Bs):
    lo=-(-19*B//4); hi=21*B//4
    c=bisect.bisect_right(allp,hi)-bisect.bisect_left(allp,lo); mins=min(mins,c)
    g=2**19; E=g//T; M=g**3//(8*E); A,C=bound(M,800,5*B//8,21*B//4)
    r=F(A*A,C)/M
    if worst is None or r<worst[0]: worst=(r,a,B)
print('least eligible primes per slice',mins,' weakest slice at g=2^19:',float(worst[0]*100),worst[1:])
print('max threshold over slices', max(thr(800,5*B//8,21*B//4) for B in set(Bs)), ' M at g=2^19 =', 2**51)
