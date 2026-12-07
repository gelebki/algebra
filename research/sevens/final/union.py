# Exact check of the selector obligation for the union U of certified residual rules.
# For a given n: every k (all residues, not a selector), every dyadic G = 2^g, every rule in U.
# U (all unconditional Lean theorems):
#  E  six_of_divisor at G:   G | r, m = r/G - G^2 + 1 in [0, G^2], NotExc(m)      (contains six_equal_eight)
#  W0 six_window_even:       2G | r, 12G^3 <= r + 2G <= 16G^3
#  W1 six_window_123:        G | r, 12G^3 <= r + 2G <= 13G^3
#  F  (4,5,6) safe classes:  G | r, m = r/G + 5 - 135G^2 in [0, 64G^2], safe64(m mod 64)
import sys, random, math
def Q(k): return (k**3-k)//6
def NotExc(N):
    if N==0: return True
    while N%4==0: N//=4
    return N%8!=7
SAFE64={x for x in range(64) if x%16==10}|{16,24,40,48,56}
def icbrt(x):
    y=int(round(x**(1/3)))
    while y**3>x: y-=1
    while (y+1)**3<=x: y+=1
    return y
def kmax_le(v):  # largest k with Q(k) <= v
    if v<0: return -1
    k=icbrt(6*v)+2
    while Q(k)>v: k-=1
    return k
def roots(n,g):  # k mod 2^(g+1) with 2^g | n - Q(k)  <=>  k^3-k == 6n mod 6*2^g ; mod-3 part automatic
    S=[0,1]; M=2
    for j in range(1,g+1):
        T=[]
        for s in S:
            for c in (s,s+M):
                if (c**3-c-6*n)%(2*M)==0: T.append(c)
        S=T; M*=2
    return S, M  # residues mod M = 2^(g+1)
def rules(r,G):
    out=[]
    if r%G: return out
    s=r//G
    m=s-G*G+1
    if 0<=m<=G*G and NotExc(m): out.append('E')
    if s%2==0 and 12*G**3<=r+2*G<=16*G**3: out.append('W0')
    if 12*G**3<=r+2*G<=13*G**3: out.append('W1')
    mf=s+5-135*G*G
    if 0<=mf<=64*G*G and (mf%64) in SAFE64: out.append('F')
    return out
def cover(n, want_all=False):
    hits=[]
    for g in range(2, 40):
        G=2**g
        if G**3 > 2*n+10: break
        S,M=roots(n,g)
        # residual windows over all rules at this G: r in [lo, hi]
        lo=max(0, G**3-G); hi=max(2*G**3, 16*G**3, 135*G**3+64*G**3)
        kl=kmax_le(n-hi-1)+1; kh=kmax_le(n-lo)
        if kh<0: continue
        kl=max(kl,0)
        for s in S:
            k=kl+((s-kl)%M)
            while k<=kh:
                rs=rules(n-Q(k),G)
                if rs:
                    hits.append((k,g,rs))
                    if not want_all: return hits
                k+=M
    return hits
if __name__=='__main__':
    B=600034713267865034226469569
    rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
    N=int(sys.argv[1]); fails=[]
    for _ in range(N):
        n=rng.randrange(B+1, 1000*B)
        if not cover(n): fails.append(n)
    print('sampled',N,'n in (B,1000B]; uncovered by U over ALL k:',len(fails))
    for n in fails[:5]: print('  ',n)
