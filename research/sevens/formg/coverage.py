"""Step 4. Single modulus g = 2^i (i large), seventh index k = 6t, t < g, Q(6t) = n (mod g): residual
r = n - Q(k) in (n - 36 g^3, n], g | r.  A rule = centres c_i*g (c from rules.json scaled by mu, or the
unimodular B itself): r = 2*sum Q(c_i g) + g*M, automatic window 0 <= M <= cmin^3 g^2, i.e.
p = r/g^3 in [sum c^3/3, sum c^3/3 + cmin^3] (+O(g^-2)).  M = r/g - R0/g with
R0/g = sum (c_i^3 g^2 - c_i)/3.  M is certified if mu | M, lam*(M/mu) mod K is forced, and the
three-square exception of 5*lam*M/mu (B=G) or lam*M/mu (B=I) is DECIDED false by the class
(classes whose 2-adic valuation is too high to decide are counted as uncovered).
For p on a grid and every class tau = r/g mod L (L = lcm of moduli) and every g-type (i mod period),
reports the covered fraction; also the pure geometric union of windows."""
import json, sys
from math import gcd
from fractions import Fraction as F
rules=json.load(open('rules.json'))
base=[dict(B=(1,1,5),c=(1,1,5),lam=1,det=1,K=64,forced=list(range(64))),
      dict(B=(1,1,1),c=(1,1,1),lam=1,det=1,K=64,forced=list(range(64)))]
MUS=range(1,int(sys.argv[1]) if len(sys.argv)>1 else 7)
def lcm(a,b): return a*b//gcd(a,b)
def nonexc_decided(N,K2):
    """N = value mod 2^a (K2=2^a). True if every integer = N mod 2^a is NOT 4^e(8l+7)."""
    v=0; NN=N%K2
    if NN==0: return False
    while NN%4==0 and v+2<=__import__('math').log2(K2): NN//=4; v+=2
    a=int(__import__('math').log2(K2))
    if a-v<3: return False
    return NN%8!=7
R=[]
for r in base+[dict(x,B=tuple(x['B']),c=tuple(x['c'])) for x in rules]:
    for mu in MUS:
        c=tuple(mu*x for x in r['c']); K=r['K']*mu
        K2=1
        while K%(2*K2)==0: K2*=2
        cert=set()
        for M in range(K):
            if M%mu: continue
            Mp=(M//mu)
            rho=(r['lam']*Mp)%r['K']
            if rho not in r['forced']: continue
            val=(5 if r['B']==(1,1,5) else 1)*r['lam']*Mp
            if nonexc_decided(val%K2 if K2>1 else 0,K2//mu if (K2//mu)>=8 else 1): cert.add(M)
        if not cert: continue
        lo=F(sum(x**3 for x in c),3); hi=lo+min(c)**3
        R.append(dict(c=c,mu=mu,K=K,cert=cert,lo=lo,hi=hi,src=str(r['B'])+str(r['c'])))
L=1
for r in R: L=lcm(L,r['K'])
odd=L
while odd%2==0: odd//=2
print('rules',len(R),'L',L,'odd part',odd)
# g = 2^i: g^2 mod 3*odd periodic in i
per=1
while pow(4,per,3*odd)!=1: per+=1
def R0g(c,i,mod):
    m3=3*mod; g2=pow(4,i,m3)
    return sum((x**3*g2-x)%m3 for x in c)%m3//3 if all(((x**3*g2-x)%3==0) for x in c) else None
def R0g_mod(c,i,K):
    # exact (sum (c^3 g^2 - c)/3) mod K for g=2^i, i large (i >= 2-adic exponent of K)
    m3=3*K; g2=pow(2,2*i,m3); tot=sum(x**3*g2-x for x in c)
    assert tot%3==0
    return (tot//3)%K
I0=40   # i large; i and i+per give the same residues modulo 3*odd, and 2-adic part is 0
pts=sorted(set([r['lo'] for r in R]+[r['hi'] for r in R]))
segs=[(a,b) for a,b in zip(pts,pts[1:])]
def cov_at(p,i):
    act=[r for r in R if r['lo']<=p<=r['hi']]
    covered=bytearray(L)
    for r in act:
        sh=R0g_mod(r['c'],i,r['K'])
        for tau in range(L):
            if not covered[tau] and ((tau-sh)%r['K']) in r['cert']: covered[tau]=1
    return sum(covered)/L, len(act)
PMAX=F(int(sys.argv[2]) if len(sys.argv)>2 else 400)
geo=[]; 
for a,b in segs:
    if a>PMAX: break
    mid=(a+b)/2; act=[r for r in R if r['lo']<=mid<=r['hi']]
    geo.append((a,b,len(act)))
gaps=[(float(a),float(b)) for a,b,n in geo if n==0]
print('geometric gaps (no window at all) below',float(PMAX),':',gaps[:20], '... largest:',max(((b-a,a,b) for a,b in gaps),default=None))
res=[]
for a,b,n in geo:
    if n==0: continue
    mid=(a+b)/2
    fr=min(cov_at(mid,I0+j)[0] for j in range(per))
    res.append((a,b,fr,n))
full=[(float(a),float(b)) for a,b,fr,n in res if fr==1.0]
print('segments with 100% certified residue coverage (all g-types):',len(full),full[:10])
best=max(res,key=lambda t:t[2])
print('best segment',float(best[0]),float(best[1]),'coverage',best[2],'rules active',best[3])
# longest run of full coverage
run=[];cur=None
for a,b,fr,n in res:
    if fr==1.0:
        cur=(cur[0],b) if cur and cur[1]==a else (a,b)
        run.append(cur)
print('longest full-coverage interval:',max(((float(b-a),float(a),float(b)) for a,b in run),default=None))
import statistics
print('coverage quantiles over segments:',[round(x,3) for x in statistics.quantiles([t[2] for t in res],n=10)])
from collections import Counter
mid=(best[0]+best[1])/2
for j in range(per):
    i=I0+j
    act=[r for r in R if r['lo']<=mid<=r['hi']]
    unc=[tau for tau in range(L) if not any(((tau-R0g_mod(r['c'],i,r['K']))%r['K']) in r['cert'] for r in act)]
    if unc:
        print('g-type i mod',per,'=',j,': uncovered',len(unc),'of',L,'; mod 64 classes',sorted(Counter(t%64 for t in unc))[:20],'; mod 45 classes',len(set(t%45 for t in unc)))
        print('   active rules:',[(r['src'],r['mu'],r['c']) for r in act]); break
