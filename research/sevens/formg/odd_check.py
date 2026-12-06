"""(1) Exact combined whole-band fraction (p/4, theta/16 grid, (1,4,4) extension): the 4|n quarter credited with the plus
branch (per-bin max, disjoint p-bins), the other three classes with the even branch.  (2) Finite-g check of the odd
(plus) model: actual n = Q(x) + D*S' (x = 4u+1 < D) at i = 18, model bit vs exact class-mode evaluation."""
import pickle, random, sys
from fractions import Fraction as F
bins=pickle.load(open('odd_bins.pkl','rb'))
fr=lambda t: F(t[0],t[1])
even4=sum(fr(b['even']) for _,b in bins)/len(bins); plus4=sum(fr(b['plus']) for _,b in bins)/len(bins)
mx4=sum(max(fr(b[k]) for k in b) for _,b in bins)/len(bins)
total_even=F(6355953,9175040)
even_other=(total_even-F(1,4)*even4)/F(3,4)
comb=F(1,4)*mx4+F(3,4)*even_other
print('even on 4|n:',even4,float(even4),' even on the other classes:',float(even_other))
print('combined whole-band lower bound:',comb,'~',float(comb))
# (2) finite-g check
sys.argv=[sys.argv[0],'EXT144']
src=open('density_odd.py').read().split('PB_,TB_=4,16')[0]
exec(src)
I=18; g=1<<I; Dg=g//4; rng=random.Random(4); bad=0; tested=0
for _ in range(40):
    p=F(50)+F(rng.randrange(1400),4); th=F(rng.randrange(16),16)
    act=act_branch(p,p+F(1,4),th,th+F(1,16),F(1,6))
    for _ in range(10):
        u=rng.randrange(int(th*Dg)//4,int((th+F(1,16))*Dg)//4); x=4*u+1
        if not (th*Dg<=x<(th+F(1,16))*Dg): continue
        q0=Q(x); Slo=int(-(-(p*g**3-q0)//Dg)); Shi=int(((p+F(1,4))*g**3-q0-1)//Dg)
        S=rng.randrange(Slo,Shi+1); n=q0+Dg*S; assert n%4==0
        model=False
        uval=U1odd['plus'][u%MA]
        for (fi,d,j) in act:
            f=frames[fi]; h=1<<(d-D1)
            base=(j*int(uval)+(-h*sum(f['c'])*inv3)%MA)%MA
            if ALLOW[(fi,d)][(S-base)%MA]: model=True; break
        actual=False
        for (fi,d,j) in act:
            f=frames[fi]; H=1<<(I+d); k=x+j*Dg; rr=n-Q(k)-R0(f['c'],H)
            if rr%H: continue
            m=rr//H; assert 0<=m<=f['cap']*H*H, 'window'
            if (f['lam']*m)%f['K'] in f['forced'] and safe_class(f['f']*(m%64),v2(f['f']*64)): actual=True; break
        tested+=1; bad+=(model!=actual)
print(f'odd-branch finite-g check at i={I}: {tested} actual n, model vs exact disagreements: {bad}')
