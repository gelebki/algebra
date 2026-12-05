"""A111 repair rules  h = (3^f/2^j) H,  w = lambda_i + s H.
Valid on tau in [T1,T2] for every lambda in [0,H) iff (s+1)^3/6 + ht^3 < T1  and  T2 < s^3/6 + 2 ht^3  (ht = h/H),
with margin for lower-order terms. Conditions: digits Omega_i = s (mod 2^(4-j)) [even root] / (mod 2^(3-j)) [odd],
3-adic: tet(lambda_i + sH) = n (mod 3^f)."""
from fractions import Fraction as Fr
T1,T2=Fr(935),Fr(1873,2)
EPS=Fr(1,1000)
rules=[]
for f in range(0,5):
    for j in range(0,4):
        ht=Fr(3**f,2**j)
        if ht>16: continue
        for s in range(0,40):
            if (s+1)**3/Fr(6)+ht**3 < T1-EPS and T2+EPS < s**3/Fr(6)+2*ht**3:
                for root in ('even','odd'):
                    bits=(4-j) if root=='even' else (3-j)
                    if bits<0: continue
                    rules.append(dict(f=f,j=j,ht=ht,s=s,root=root,bits=bits))
for r in rules:
    print(f"h = {r['ht']}H  (f={r['f']}, j={r['j']}), s={r['s']}, {r['root']} root: Omega = {r['s']} mod 2^{r['bits']},  tet(lambda+{r['s']}H) = n mod 3^{r['f']}")
print(len(rules),'rules')
