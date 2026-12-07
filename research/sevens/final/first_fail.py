from union import *
from sympy import divisors, factorint
B=600034713267865034226469569
n=B+1
while cover(n): n+=1
print('first n > B uncovered by U over all k:', n, ' offset from B:', n-B)
# count candidates examined (all k with 2^g | n-Q(k) inside some rule window), to size the finite check
tot=0
for g in range(2,40):
    G=2**g
    if G**3>2*n+10: break
    S,M=roots(n,g); hi=199*G**3; lo=G**3-G
    kl=max(0,kmax_le(n-hi-1)+1); kh=kmax_le(n-lo)
    for s in S:
        k=kl+((s-kl)%M)
        while k<=kh: tot+=1; k+=M
print('candidate (k, g) pairs checked:', tot)
# still seven? search an equal-centre certificate at a non-dyadic scale H | n - Q(k)
k0=kmax_le(n)
for k in range(k0, k0-4000, -1):
    r=n-Q(k)
    f=factorint(r, limit=10**6); sm=1
    for p,e in f.items():
        if p<10**6: sm*=p**e
    lo=int((r/2)**(1/3))-2; hi=int(r**(1/3))+2
    hit=None
    for H in divisors(sm):
        if lo<=H<=hi and H**3-H<=r<=2*H**3-H and r%H==0:
            M_=r//H-H*H+1
            if NotExc(M_): hit=(k,H,M_); break
    if hit: print('still seven: k=%d, equal centres H=%d, M=%d (M mod 8 = %d)'%(hit[0],hit[1],hit[2],hit[2]%8)); break
