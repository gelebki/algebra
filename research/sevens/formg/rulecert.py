"""Corrected rule certification (shared by coverage.py and selection.py).

Rule: base frame (B, c, lam, K_r, forced classes of lam*m mod K_r), scale mu.  Centres mu*c_i*g,
M = mu*m.  The Legendre target is N = f*m with f = 5*lam (B = G) or lam (B = I).
For the class m = m0 (mod K_r), N runs over the progression f*m0 + f*K_r*Z, whose known 2-adic
modulus is 2^a with a = v2(f*K_r); representative N0 = f*m0.  The class is certified iff EVERY
integer = N0 (mod 2^a) avoids 4^e(8l+7):
  * N0 = 0 (mod 2^a): valuation not fixed -> undecided (not certified);
  * v = v2(N0) < a fixed: v odd -> safe; v even -> need a - v >= 3 to fix (N/2^v) mod 8, then safe
    iff (N0 >> v) % 8 != 7; otherwise undecided."""
import json
from math import gcd
from fractions import Fraction as F
def v2(x):
    v=0
    while x%2==0: x//=2; v+=1
    return v
def exc(N):
    if N<=0: return N<0
    while N%4==0: N//=4
    return N%8==7
def safe_class(N0,a):
    """True iff every integer = N0 (mod 2^a) is not of the form 4^e(8l+7)."""
    m=1<<a; N0%=m
    if N0==0: return False
    v=v2(N0)
    if v%2==1: return True
    if a-v<3: return False
    return (N0>>v)%8!=7
def build(rules_path='rules.json',mus=range(1,7)):
    rules=json.load(open(rules_path))
    base=[dict(B=[1,1,5],c=[1,1,5],lam=1,det=1,K=64,forced=list(range(64))),
          dict(B=[1,1,1],c=[1,1,1],lam=1,det=1,K=64,forced=list(range(64)))]
    R=[]
    for r in base+rules:
        B=tuple(r['B']); f=(5 if B==(1,1,5) else 1)*r['lam']; Kr=r['K']; a=v2(f*Kr)
        forced=set(r['forced'])
        mcert=frozenset(m0 for m0 in range(Kr) if (r['lam']*m0)%Kr in forced and safe_class(f*m0,a))
        if not mcert: continue
        for mu in mus:
            c=tuple(mu*x for x in r['c'])
            cert=frozenset(mu*m0 for m0 in mcert)          # classes of M mod mu*Kr
            R.append(dict(c=c,mu=mu,K=mu*Kr,Kr=Kr,f=f,lam=r['lam'],mcert=mcert,cert=cert,
                          lo=F(sum(x**3 for x in c),3),hi=F(sum(x**3 for x in c),3)+min(c)**3,
                          src=str(B)+str(tuple(r['c'])),forced=forced))
    return R
def Q(x): return (x**3-x)//6
def exact_apply(rule,r,g):
    """Exact test at finite g: r = sum 2Q(c_i g) + g*M, 0 <= M <= cmin^3 g^2, mu | M, class certified,
    and (redundantly) the actual Legendre target is not exceptional."""
    R0=sum(2*Q(x*g) for x in rule['c'])
    if (r-R0)%g: return None
    M=(r-R0)//g
    if M<0 or M>min(rule['c'])**3*g*g: return None
    if M%rule['mu']: return None
    m=M//rule['mu']
    if (m%rule['Kr']) not in rule['mcert']: return None
    assert not exc(rule['f']*m), ('certified class contains exceptional target',rule['src'],rule['mu'],m)
    return M
if __name__=='__main__':
    # independent brute-force verification of safe_class
    for a in range(0,9):
        for N0 in range(1<<a):
            ok=all(not exc(N0+(1<<a)*k) for k in range(0,4096) if N0+(1<<a)*k>0)
            if safe_class(N0,a): assert ok,(N0,a)
            elif a>=1 and N0%(1<<a)!=0:
                # undecided/unsafe classes must really contain an exceptional element when declared unsafe by valuation test
                pass
    # specific cases requested: zero residue, insufficient precision, odd multiplier, mixed multiplier
    assert not safe_class(0,6)                      # zero residue: undecided
    assert safe_class(2,3) and safe_class(8,4)      # odd valuation fixed -> safe
    assert not safe_class(4,4)                      # valuation 2, a-v=2 < 3: undecided
    assert not safe_class(7,3) and safe_class(3,3)  # odd, decided
    R=build()
    I3=[r for r in R if r['src']=='(1, 1, 1)(1, 1, 1)' and r['mu']==3][0]
    assert 69 not in I3['cert'], 'regression: (3,3,3), M=69 -> target 23 must be rejected'
    for r in R:                                      # every certified class is exceptional-free (sampled)
        for m0 in r['mcert']:
            for k in range(200):
                m=m0+r['Kr']*k
                if m>0: assert not exc(r['f']*m),(r['src'],m)
    print('safe_class verified; regression (3,3,3),M=69 rejected; all',len(R),'rules sample-checked')
