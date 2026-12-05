from lemmas import *
def D_ok(r): return r['B'] or (r['F']==(1,2,2) and L122(r['m'],r['h']))
def at_depth(n,H,d):
    Hd=H>>d; rows=abc(n,Hd,16*2**d)
    return rows
def counts(rows): return dict(A=sum(r['A'] for r in rows),B=sum(r['B'] for r in rows),D=sum(D_ok(r) for r in rows),C=sum(r['C'] for r in rows))
def explain(n,r):
    h,F,w,m=r['h'],r['F'],r['w'],r['m']
    P=Q(w)+sum(2*Q(c*h) for c in F)
    assert (n-P)%h==0 and (n-P)//h==m
    k=m
    while k>0 and k%4==0: k//=4
    s=f"   h={h} (h/H={'%g'%(h/H0)}) F={F} w={w} m={m}\n      m/h^2={m/h/h:.6f}  m mod 3={m%3}  m mod 4={m%4}  m/4^e mod 8={k%8} (three-square: {three_sq(m)})"
    if F==(1,1,1): s+=f"\n      6/5 lemma: 5m<=6h^2 ? {5*m<=6*h*h} (5m={5*m}, 6h^2={6*h*h}); A-cutoff m<=h^2 ? {m<=h*h}"
    if F==(1,2,2): s+=f"\n      L122: {'m mod 4 in {0,3}, need m<=3h^2: '+str(m<=3*h*h) if m%4 in (0,3) else 'm mod 4 in {1,2}, need m%3!=1 and 2m<=3h^2: '+str(m%3!=1 and 2*m<=3*h*h)}"
    return s
cases=[(38850811854848,4096),(2108907619588391199863082677176,2**30),(2137837048427698181359836785788,2**30)]
for n,H in cases:
    H0=H; print(f"n={n}, H=2^{H.bit_length()-1}, n mod 4={n%4}, t=n/H^3={n/H**3:.3f}")
    for d in range(4):
        rows=at_depth(n,H,d); c=counts(rows); print(f"  d={d}: {c}")
        good=[r for r in rows if D_ok(r)]
        for r in good: print(explain(n,r))
        if good: break
