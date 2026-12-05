"""Exact all-scale exclusion for a concrete n (step 4).  kmax = max{k : Q(k) <= n}, delta = n - Q(kmax).
For a frame c at physical scale H (any H = mu*2^j, mu <= MU, j >= 0): impossible if R0 > n or R0 + cmin^3 H^3 < delta
(every residual r = n - Q(k) with Q(k) <= n satisfies r >= delta).  Otherwise the allowed k are those with
n - R0 - cmin^3 H^3 <= Q(k) <= n - R0, all of which are tested exactly (rules2.witnesses restricted to this H)."""
import sys
from rules2 import load_raw, witnesses, R0, Q, icbrt
raw=load_raw()
def kmax_of(n):
    k=icbrt(6*n)+2
    while Q(k)>n: k-=1
    return k
def scan(n,MU=32):
    km=kmax_of(n); delta=n-Q(km)
    tested=0; hits=[]
    for mu in range(1,MU+1):
        j=0
        while True:
            H=mu<<j
            lo_ok=[r for r in raw if R0(r['c'],H)<=n and R0(r['c'],H)+r['cmin']**3*H**3>=delta]
            if all(R0(r['c'],H)>n for r in raw): break
            if lo_ok:
                tested+=1
                w=witnesses(n,H,lo_ok,'exact')
                if w: hits.append((mu,j,w[0]))
            j+=1
    return km,delta,tested,hits
for n,dexp in ((180775007426748561734653856542788397407,48532286056752357495507237),
               (281796335106402180168438741161621357857,836875284337062726585433)):
    km,delta,tested,hits=scan(n)
    assert delta==dexp, (delta,dexp)
    print(f'n={n}: kmax={km}, delta={delta} (regression OK); physical scales not excluded: {tested}; witnesses: {hits[:3]}',flush=True)
