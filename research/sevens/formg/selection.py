"""Step 3: selection at the ORIGINAL n level (exact integers).
g = largest 2^i with 50 g^3 <= n  (n/g^3 in [50,400)).  Candidates: every k with tet(k) = n (mod g'),
tet(k) <= n, for the scale(s) g' tested; residual r = n - tet(k) (divisible by g'); a rule applies iff
rulecert.exact_apply(rule, r, g') (exact finite-g window, divisibility, certified class).
For 4 !| n only even k can have g' | n - tet(k) (Lean: even_roots_of_not_four_dvd).
Usage: python3 selection.py SAMPLES I SEED MUMAX [MODE: class|exact] [SCALES e.g. -2,-1,0,1,2]"""
import sys, random, pickle
sys.path.insert(0,'../cover')
from menu import roots2
from rulecert import build, exact_apply, Q
SAMPLES=int(sys.argv[1]); I=int(sys.argv[2]); rng=random.Random(int(sys.argv[3])); MUMAX=int(sys.argv[4])
R=build('rules.json',range(1,MUMAX+1))
MODE=sys.argv[5] if len(sys.argv)>5 else 'class'
SC=[int(x) for x in sys.argv[6].split(',')] if len(sys.argv)>6 else [0,-1,1]
from rulecert import exc
def apply(rule,r,g):
    if MODE=='class': return exact_apply(rule,r,g)
    R0=sum(2*Q(x*g) for x in rule['c'])
    if (r-R0)%g: return None
    M=(r-R0)//g
    if M<0 or M>min(rule['c'])**3*g*g or M%rule['mu']: return None
    m=M//rule['mu']
    if (rule['lam']*m)%rule['Kr'] not in rule['forced'] or exc(rule['f']*m): return None
    return M
B=600034713267865034226469569
def cands(n,i,parity=None):
    g=1<<i; out=[]
    for r in roots2(n%g,i):
        if parity=='even' and r%2: continue
        k=r
        while Q(k)<=n:
            out.append(k); k+=2*g
    return out
def hit(n,i,parity=None):
    g=1<<i; res=[]
    for k in cands(n,i,parity):
        r=n-Q(k); assert r%g==0
        p=r/g**3
        for rule in R:
            if rule['lo']-1e-6<=p<=rule['hi']+1e-6:
                M=apply(rule,r,g)
                if M is not None: return (k,rule['src'],rule['mu'],M)
    return None
g=1<<I
stats={}; fails=[]
for _ in range(SAMPLES):
    while True:
        n=rng.randrange(50*g**3,400*g**3)
        if __import__('os').environ.get('HARD')!='1' or (n%4 and n%5 in (2,3)): break
    assert n>B
    i=I
    four=(n%4==0)
    cls=('4|n' if four else ('4!|n, n=2,3 mod 5' if n%5 in (2,3) else '4!|n, other'))
    par=None if four else 'even'
    h0=hit(n,i,par)
    h1=h0
    for d in SC:
        if h1: break
        if d: h1=hit(n,i+d,par)
    st=stats.setdefault(cls,[0,0,0]); st[0]+=1; st[1]+=(h0 is None); st[2]+=(h1 is None)
    if h1 is None: fails.append(n)
for c,(tot,f0,f1) in sorted(stats.items()):
    print(f'[{MODE}, mu<={MUMAX}] {c}: samples {tot}; miss at scale g alone {f0} ({f0/tot:.3f}); miss at scales g*2^{SC} {f1} ({f1/tot:.3f})')
pickle.dump(fails,open(f'sel_fails_{I}_{sys.argv[3]}.pkl','wb'))
print('first full misses:',fails[:3])
