"""Exact ternary singleton-lift filter for the three-pair selector."""
from random import Random

def f(j, E, p, r, R):
    return 3*E*R-j*(3*r*r-1)-6*p*j*j*r-4*p*p*j*j*j

def progressions(a, B, E, p, r, R):
    assert a>=1 and p%3
    d=3**a
    period=3*d
    p,r,R=p%period,r%period,R%period
    def ell(j):return (f(j,E,p,r,R)+d*(B%3))%period
    roots=[]
    for t in range(3):
        j=t
        power=3
        for _ in range(a):
            roots_=[j+power*s for s in range(3) if ell(j+power*s)%(3*power)==0]
            assert len(roots_)==1
            j=roots_[0]
            power*=3
        roots.append(j)
    return roots,period

def eligible_in(L,U,roots,period):
    ans=[]
    for j in roots:
        ans.extend(range(L+(j-L)%period,U+1,period))
    return sorted(ans)

if __name__=='__main__':
    rng=Random(882139)
    scanned=survivors=0;by_a={}
    for _ in range(3000):
        k=rng.randrange(26,104);i=rng.randrange(21)
        h=2**k;p=2**(k-i);E=2**i
        r=2*rng.randrange(h);R=rng.randrange(-h*h,8*h*h)
        a=rng.randrange(1,11);d=3**a
        cf=[rng.randrange(1,100) for _ in range(3)]
        A=sum(t**3 for t in cf);B=sum(cf)
        L=rng.randrange(-E,2*E);U=L+rng.randrange(0,2000)
        roots,q=progressions(a,B,E,p,r,R)
        actual=eligible_in(L,U,roots,q)
        brute=[j for j in range(L,U+1) if (f(j,E,p,r,R)-d*(A*d*d*p*p-B))%q==0]
        assert actual==brute,(k,i,r,R,a,L,U,cf,actual,brute)
        scanned+=U-L+1; survivors+=len(actual)
        old,yes=by_a.get(a,(0,0));by_a[a]=(old+U-L+1,yes+len(actual))
    print('3000 exact CRT/brute-force interval checks agree')
    print('Lift indices screened:',scanned,'; integrality survivors:',survivors)
    for a,(count,yes) in sorted(by_a.items()):print(a,count,yes)
