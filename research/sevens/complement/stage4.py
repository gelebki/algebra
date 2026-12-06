"""Stage 4: stubborn n (survive even the hypothetical all-odd 445 rule).  For each n, centre triple c, scale H = D 2^dd
(dd = 0..4) and seventh index k = 2(t + jD): exact numerator 3r + S1 H - S3 H^3 divisible by 3H, 0 <= m <= S3 H^2
(necessary envelope).  Then: local test of c1X^2+c2Y^2+c3Z^2 = m modulo 64, 9, 25, 49, 121; then a bounded search
(|X_i| <= c_i H) via Cornacchia on the binary remainder for many Z.  Outcomes: dead(size/div), impossible(q), witness, undecided."""
import json, sys, itertools, random, collections, time
from sympy.solvers.diophantine.diophantine import cornacchia
from sympy import isprime
from math import isqrt, gcd
sys.path.insert(0,'.')
from pilot import tet, find_t
TRIPLES=[(1,1,1),(1,1,5),(1,4,4),(2,2,5),(2,5,8),(4,4,5),(1,1,2),(1,2,2),(4,5,5),(2,3,6)]
MODS=[64,9,25,49,121]
_loc={}
def local_ok(c,m):
    for q in MODS:
        key=(c,q)
        if key not in _loc:
            vals=set()
            sq=[x*x%q for x in range(q)]
            for a in set(sq):
                for b in set(sq):
                    for d in set(sq): vals.add((c[0]*a+c[1]*b+c[2]*d)%q)
            _loc[key]=vals
        if m%q not in _loc[key]: return q
    return None
def binary_rep(a,b,M,ba,bb):
    """a X^2 + b Y^2 = M with |X|<=ba, |Y|<=bb; try primitive and g^2-scaled (g small)."""
    if M<0: return None
    if M==0: return (0,0)
    for g in range(1,30):
        if M%(g*g): continue
        Mg=M//(g*g)
        if not (isprime(Mg) or (Mg%2==0 and isprime(Mg//2)) or (Mg%a==0 and isprime(Mg//a)) or (Mg%b==0 and isprime(Mg//b))): continue
        try: sols=cornacchia(a,b,Mg)
        except Exception: sols=set()
        for x,y in (sols or []):
            X,Y=g*x,g*y
            if a*X*X+b*Y*Y==M and abs(X)<=ba and abs(Y)<=bb: return (X,Y)
        # also b,a order
        if a!=b:
            try: sols=cornacchia(b,a,Mg)
            except Exception: sols=set()
            for y,x in (sols or []):
                X,Y=g*x,g*y
                if a*X*X+b*Y*Y==M and abs(X)<=ba and abs(Y)<=bb: return (X,Y)
    # Y = 0 or X = 0
    for (p,bp) in ((a,ba),(b,bb)):
        if M%p==0:
            r=isqrt(M//p)
            if r*r==M//p and r<=bp: return (r,0) if p==a else (0,r)
    return None
def search(c,m,H,tries,rng):
    # iterate the coordinate with the largest coefficient: Z for c[2]
    order=sorted(range(3),key=lambda i:-c[i]); i0,i1,i2=order
    zmax=min(c[i0]*H, isqrt(m//c[i0]))
    cand=list(range(0,min(zmax,tries)+1))+[rng.randrange(0,zmax+1) for _ in range(tries)]
    for z in cand:
        M=m-c[i0]*z*z
        r=binary_rep(c[i1],c[i2],M,c[i1]*H,c[i2]*H)
        if r is not None:
            v=[0,0,0]; v[i0]=z; v[i1]=r[0]; v[i2]=r[1]
            assert sum(c[i]*v[i]**2 for i in range(3))==m
            return v
    return None
def analyse(n,i,tries=400):
    g=2**i; D=g//4; t=find_t(n,D,i-2); rng=random.Random(n%1000003)
    out=[]
    for c in TRIPLES:
        S3=sum(x**3 for x in c); S1=sum(c)
        for j in range(64):
            k=2*(t+j*D); r=n-tet(k)
            if r<=0: break
            for dd in range(5):
                H=D<<dd; num=3*r+S1*H-S3*H**3
                if num<0: continue
                if num%(3*H): continue
                m=num//(3*H)
                if m>S3*H*H: continue
                q=local_ok(c,m)
                if q: out.append((c,j,dd,'impossible mod %d'%q,m)); continue
                v=search(c,m,H,tries,rng)
                out.append((c,j,dd,'witness' if v else 'undecided',m,v))
    return out
if __name__=='__main__':
    res={}
    for i in (40,52):
        ns=[int(x) for x in json.load(open(f'stubborn_{i}.json'))]
        for n in ns:
            t0=time.time(); a=analyse(n,i)
            res[str(n)]={'i':i,'slots':[(list(s[0]),s[1],s[2],s[3],str(s[4]),[str(x) for x in s[5]] if len(s)>5 and s[5] else None) for s in a]}
            st=collections.Counter(s[3].split(' mod')[0] for s in a)
            w=[s for s in a if s[3]=='witness']
            print(i,n,'slots',len(a),dict(st),'first witness:',(w[0][0],w[0][1],w[0][2]) if w else None,f'{time.time()-t0:.1f}s',flush=True)
    json.dump(res,open('stage4.json','w'))
