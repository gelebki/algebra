"""REPORT25: the frozen one-row selector (three equal-centre pairs + one even singleton).
  n = Q(r) + sum_{j=1..3} [Q(g+x_j) + Q(g-x_j)] = Q(r) + 6Q(g) + g(x1^2+x2^2+x3^2),   6Q(g) = g^3 - g.
h = 2^k with h^3 <= n < 8h^3; scales g = 2^u 3^a, 4 <= u <= k, h/32 <= g <= 2h (i = k - u).
Integrality: g | n - Q(r) - (g^3 - g)  <=>  Q(r) == n (mod g)  (g | g^3 - g).
  * even branch: v -> Q(2v) is a bijection mod 2^u, so r == 2v (mod 2^(u+1)) is unique;
  * a >= 1: 2Q(3w+s) = 9w^3 + 9 s w^2 + (3s^2-1) w for s in {-1,0,1}; the difference quotient
    9(w^2+ww'+w'^2) + 9s(w+w') + (3s^2-1) is a unit mod 3, so each s gives one w mod 3^a, i.e. r mod 3^(a+1);
  * CRT: three progressions of step L = 6g (a >= 1), one of step 2g (a = 0).
Box: |x_j| <= g  <=  0 <= M <= g^2  <=>  n - 2g^3 + g <= Q(r) <= n - g^3 + g.
Uniqueness: Q(r+2g) - Q(r) = g(3r^2 + 6rg + 4g^2 - 1)/3 >= (4g^3 - g)/3 > g^3 (r >= 0, g >= 2), so each
progression (step >= 2g) has at most one member in the window.
Pass: M = (n - Q(r) - g^3 + g)/g is a sum of three squares (Legendre, exact: M = 0 allowed; M != 4^e(8b+7))."""
def Q(x): return (x**3-x)//6
def three_squares(M):
    if M<0: return False
    if M==0: return True
    while M%4==0: M//=4
    return M%8!=7
def icbrt_Q_ge(T):
    """least r >= 0 with Q(r) >= T"""
    if T<=0: return 0
    lo,hi=0,1
    while Q(hi)<T: hi*=2
    while lo<hi:
        mid=(lo+hi)//2
        if Q(mid)>=T: hi=mid
        else: lo=mid+1
    return lo
def even_root(n,u):
    """r == 2v mod 2^(u+1) with Q(2v) == n mod 2^u (bit lifting)"""
    v=0
    for b in range(u):
        if (Q(2*v)-n)%(1<<(b+1)): v+=1<<b
    assert (Q(2*v)-n)%(1<<u)==0
    return (2*v)%(1<<(u+1))
def ternary_roots(n,a):
    """for s in (-1,0,1): r_s mod 3^(a+1) with r_s == s (mod 3) and Q(r_s) == n (mod 3^a)"""
    out={}
    for s in (-1,0,1):
        w=0
        for b in range(a):
            m=3**(b+1)
            for t in range(3):
                ww=w+t*3**b
                if (9*ww**3+9*s*ww*ww+(3*s*s-1)*ww-2*n)%m==0: w=ww; break
            else: raise AssertionError
        r=(3*w+s)%(3**(a+1))
        assert a==0 or (Q(r)-n)%(3**a)==0
        out[s]=r
    return out
def crt(x,mx,y,my):
    return (x+mx*((y-x)*pow(mx,-1,my)%my))%(mx*my)
def kof(n):
    k=(n.bit_length()-1)//3
    while 8**(k+1)<=n: k+=1
    while 8**k>n: k-=1
    return k
def scales(n):
    """(a, u) with 4 <= u <= k, h/32 <= 2^u 3^a <= 2h, ordered by a then by i = k-u"""
    k=kof(n); h=1<<k; out=[]
    a=0
    while 3**a*16<=2*h:
        for u in range(k,3,-1):
            g=(1<<u)*3**a
            if 32*g>=h and g<=2*h: out.append((a,u))
        a+=1
    return k,out
def shots_at(n,a,u):
    """all shots at scale g = 2^u 3^a: list of (branch s, status, r, M)"""
    g=(1<<u)*3**a; e=even_root(n,u)
    if a==0: progs=[(None,e,2*g)]
    else:
        T=ternary_roots(n,a); progs=[(s,crt(e,1<<(u+1),T[s],3**(a+1)),6*g) for s in (-1,0,1)]
    lo_T=n-2*g**3+g; hi_T=n-g**3+g
    rmin=icbrt_Q_ge(lo_T)
    out=[]
    for (s,c,L) in progs:
        r=rmin+((c-rmin)%L)
        if Q(r)>hi_T or hi_T<0:
            out.append((s,'no root in window',None,None)); continue
        assert Q(r+L)>hi_T                                      # uniqueness (proved), checked
        X=n-Q(r)-g**3+g; assert X%g==0
        M=X//g; assert 0<=M<=g*g
        out.append((s,'pass' if three_squares(M) else 'root in window, M forbidden',r,M))
    return out
def select(n,amax=None,verbose=False):
    """first passing shot in (a, i) order; per-level miss report"""
    k,S=scales(n); levels={}
    for (a,u) in S:
        if amax is not None and a>amax: break
        for (s,st,r,M) in shots_at(n,a,u):
            levels.setdefault(a,[]).append((k-u,s,st,r,M))
    first=None
    for a in sorted(levels):
        hits=[x for x in levels[a] if x[2]=='pass']
        if hits and first is None: first=(a,hits[0])
    return k,levels,first
