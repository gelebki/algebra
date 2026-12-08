from lift_classes import f, progressions, eligible_in
from functools import lru_cache
from random import Random
import re
G=32768
S=2**34
src=__import__('pathlib').Path(__file__).with_name('turbo.cpp').read_text().split('static const int raw[][4]={')[1].split('};')[0]
rows=[(int(a),tuple(map(int,(b,c,d)))) for a,b,c,d in re.findall(r'\{(\d+),(\d+),(\d+),(\d+)\}',src)]
@lru_cache(None)
def qres(row,m):
    v=1;N=(1<<m)-1
    for a in row:
        v2=0
        for x in {a*y*y%m for y in range(m)}:
            v2|=((v<<x)|(v>>(m-x)))&N
        v=v2
    return v
def good(row,m,x):
    return qres(row,m)>>(x%m)&1
def candidates(x,n,k,r,R,maxa=10):
    Lx=x*S//G-1;Ux=x*S//G+1
    Ln=n*S//G-1;Un=n*S//G+1
    out=[]
    for i in range(21):
      E=2**i
      for a in range(maxa+1):
        d=3**a
        if d>2*E or d*256<E:continue
        dd=6*(S*E)**3;bc=(S*d)**3
        v=pow(2,k-i,3**12)
        roots0={}
        for ident,row in rows:
            A=sum(x**3 for x in row); B=sum(row); cap=min(row)**3
            fcap=(6,5) if ident in (1,5,33) else (2,1) if ident==6 else (cap,1)
            cm,cd=fcap
            C=(d/E)**3*A/3;W=(d/E)**3*cm/cd
            lo=max(-E,int((((6*max(0,Ln/S-C-W))**(1/3))-Ux/S)*E/2)-5)
            hi=min(2*E,int((((6*max(0,Un/S-C+1e-12))**(1/3))-Lx/S)*E/2)+5)
            # Exact monotonic endpoint check by binary search. The float seeds above
            # are NOT trusted: enumerate/prove the endpoints across the full range.
            def lower(j):
                z=Ux*E+2*j*S
                return z>=0 and (z**3+2*A*bc+6*cm*bc//cd)*S>=Ln*dd
            def upperfail(j):
                z=Lx*E+2*j*S
                return (z**3+2*A*bc-dd//10**12-1)*S>Un*dd
            def first(test):
                l=-E;u=2*E+1
                while l<u:
                    m=(l+u)//2
                    if test(m):u=m
                    else:l=m+1
                return l
            lo=first(lower);hi=first(upperfail)-1
            if lo>hi:continue
            if a:
                if B%3 not in roots0:roots0[B%3]=progressions(a,B,E,v,r,R)
                js=eligible_in(lo,hi,*roots0[B%3])
            else:js=range(lo,hi+1)
            for j in js:
                N=f(j,E,v,r,R)-d*(A*d*d*v*v-B)
                assert N%(3*d)==0
                M=N//(3*d);p3=3**min(6,11-a)
                if not good(row,p3,M):continue
                out.append((ident,row,A,B,d,E,j,i,a))
    return out

# Never exclude a candidate using the optional widened-cap residue rule in this audit.
def audit(x,n,k,r,R):
    C=candidates(x,n,k,r,R)
    print('Target phase and surviving geometric/integral/ternary shots:',(x,n,k,r,R),len(C),flush=True)
    bs=[]
    for rr in range(0,128,2):
     for R2 in range(256):
      valid=[]
      for row in C:
        _,cf,A,B,d,E,j,i,a=row
        M=((3*E*R2-j*(3*rr*rr-1)+d*B)*pow(3*d,-1,256))%256
        if good(cf,256,M):valid.append(row)
      bs.append((len(valid),rr,R2,valid))
    bs.sort(key=lambda t:t[:3])
    print('Minimum survivors after binary check:',bs[0][:3],flush=True)
    rng=Random(471)
    best=len(C)
    for count,rr,R2,valid in bs[:48]:
     for _ in range(1000):
        k5=k+2*3**11*rng.randrange(250)
        r5=rng.randrange(625);R5=rng.randrange(625)
        hits=[]
        for row in valid:
            _,cf,A,B,d,E,j,i,a=row
            p=pow(2,k5-i,625)
            M=(f(j,E,p,r5,R5)-d*(A*d*d*p*p-B))*pow(3*d,-1,625)%625
            if good(cf,625,M):hits.append(row)
        if len(hits)<best:
            best=len(hits);print('Best upper-bound survivors:',best,'phase:',(rr,R2,k5%500,r5,R5),flush=True)
        if not hits:return
    print('No exact modular obstruction found in tested phases.',flush=True)
if __name__=='__main__':
    audit(13504,92877,46398,1828,131303)
