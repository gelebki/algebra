"""Exact test of the lambda0 values found by c/scan2 (a=59): build n, recompute the state, and test every
menu candidate (CENTRES + DEPTH2) both in the model and exactly."""
import sys, random
from fractions import Fraction as Fr
from menu import Q
from validate3 import point, exact
import geo3, tree3
geo3.ALLOWED[0]=list(tree3.CENTRES)+tree3.DEPTH2
from tree3 import status
a=59; H=2**a; K=a+5+30; rng=random.Random(5)
res=[]
for line in open('c/hits_a.txt'):
    hi,lo=map(int,line.split()); lam0=(hi<<64)|lo
    w0=lam0+H*(32+25)
    for t in (Fr(9363920,10000),Fr(9363990,10000),Fr(9364040,10000)):
        M=2**(K-2)*27; base=Q(w0)%2**(K-2)
        r=(base+2**(K-2)*((1-base)*pow(2**(K-2),-1,27)%27))%M
        n0=int(t*H**3); n=n0-((n0-r)%M)
        G,S,ws=point(n,a)
        st=(G['I'],G['g'],G['cs'],n%1024,S['Z'][0][0]%256,S['Z'][1][0]%32,n%27,S['rho'][0][0],S['rho'][1][0],S['rho'][2][0] if len(S['rho'])>2 else (2*H-(ws[0]%H)-(ws[1]%H))%81)
        av=geo3.avail3(G)
        mok=[c for c in av if status(c,S,G['g'],G['cs'])[0]=='ok']
        ex=[c for c in av if exact(n,a,c,ws)]
        print('tau',float(t),'state',st,'f0 f+',float(G['f'][0][0]),float(G['f'][1][0]),'cands',len(av),'model-ok',len(mok),'exact-ok',len(ex),
              sorted(set((c[0],c[1],c[3],c[5][0]) for c in ex))[:6],flush=True)
        res.append((n,len(mok),len(ex)))
print('points',len(res),'model failures',sum(1 for r in res if r[1]==0),'exact failures',sum(1 for r in res if r[2]==0))
for n,m,e in res:
    if m==0: print('MODEL-FAIL n',n,'exact-ok',e); break
