# Exact verification of the identities used in the joint model.
import random
from common import *
random.seed(1)
# (1) Q(w+d r)-Q(w) == d r/3 mod r, r=3^b
for _ in range(20000):
    b=random.randint(1,12); r=3**b; w=random.randint(-10**6,10**8); d=random.randint(-50,50)
    assert (Q(w+d*r)-Q(w)-d*(r//3))%r==0
print("(1) Q(w+dr)-Q(w) = d r/3 mod r: OK")
# (2) C_F mod r == (r/3)*eps_F
for _ in range(20000):
    b=random.randint(1,12); r=3**b
    f=tuple(random.choice([('T',2*random.randint(0,40)+1),('S',random.randint(1,80))]) for _ in range(3))
    assert (const(f,r)-(r//3)*eps(f))%r==0
print("(2) C_F = (r/3) eps_F mod r: OK")
# (3) option validity and K formula mod 3^e with rho_j, U_j parametrisation
M=60
cnt=0
for _ in range(3000):
    b=random.randint(8,20); r=3**b; e=6
    n=random.randint(10**12,10**40)
    om=roots3(n,M)
    assert sum(om)%3**(M-1)==0
    f=tuple(random.choice([('T',2*random.randint(0,20)+1),('S',random.randint(1,40))]) for _ in range(3))
    C=const(f,r)
    for j in range(3):
        rho=om[j]%r; U=(om[j]-rho)//r   # U mod 3^(M-b)
        cp=((3*om[j]**2-1)*pow(2,-1,3**M))%3**M   # c_j = (3w^2-1)/2 3-adically
        for t in range(0,7):
            w=rho+t*r
            valid=((n-C-Q(w))%r==0)
            assert valid==((U-t-eps(f))%3==0)
            if valid:
                K=(n-C-Q(w))//r
                # predicted: (U-t)c'/3 + E/24 mod 3^e   (3-adically)
                P=3**e
                num=(U-t)*cp*8+Eval(f)   # = 24*pred ; must be divisible by 3
                assert num%3==0
                pred=(num//3)*pow(8,-1,P)%P
                assert K%P==pred, (K%P,pred)
                cnt+=1
print("(3) validity <=> eps = U_j - t (mod 3), and K = (U_j-t)c'_j/3 + E_F/24 (mod 3^6): OK on",cnt,"options")
# (4) sum of roots, positions, U's
for _ in range(2000):
    b=random.randint(8,20); r=3**b; n=random.randint(10**12,10**40)
    om=roots3(n,M); rho=[x%r for x in om]; U=[(x-y)//r for x,y in zip(om,rho)]
    sig=sum(rho)//r; assert sum(rho)%r==0 and sig in (1,2)
    assert (sum(U)+sig)%3**(M-1-b)==0
print("(4) sum rho_j = sigma r, sum U_j = -sigma: OK")
# (5) adjacent scales: (rho,U) at b+1 from (rho,U) at b
for _ in range(2000):
    b=random.randint(8,20); r=3**b; n=random.randint(10**12,10**40)
    om=roots3(n,M)
    for j in range(3):
        rho=om[j]%r; U=(om[j]-rho)//r; q=U%3
        rho1=om[j]%(3*r); U1=(om[j]-rho1)//(3*r)
        assert rho1==rho+q*r and U1==(U-q)//3
print("(5) scale b -> b+1: a' = (a+q)/3, U' = (U-q)/3, q = U mod 3: OK")
