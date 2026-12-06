"""Expected Watson hits per n for M = 3^b as a function of i: E = sum_b Dk_b / M_b,
Dk_b = #{k : n - M^3/4 < Q(k) < n - M^3/8} (continuous approx), n = 127.75 g^3, g = 2^i."""
import math, json, sys
def expected(i, p=127.75):
    n=p*2.0**(3*i); out=[]
    b=1
    while True:
        M=3.0**b
        if M**3/8>=n: break
        q=lambda X:(6*max(X,0))**(1/3)
        dk=q(n-M**3/8)-q(n-M**3/4)
        out.append((b,M/n**(1/3),dk/M))
        b+=1
    return out
for i in range(36,60):
    e=expected(i); tot=sum(x[2] for x in e)
    top=max(e,key=lambda x:x[2])
    print(i, f'E={tot:.4f}', 'best b=%d mu=%.3f contrib=%.4f'%top)
