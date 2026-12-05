"""Replay of actual full-menu misses: every permitted index at scales g/4..4g, every rule, with a reason.
Reasons per (k, rule): WINDOW (p outside every window), DIV (mu does not divide M / g-divisibility),
NOTFORCED (lam*m mod K_r not a forced class: some representation vector may avoid the sublattice),
EXC (forced, but the Legendre target f*m is exceptional: genuine arithmetic obstruction for that rule),
UNDEC (forced, target actually non-exceptional, but the class certificate could not decide the valuation),
OK (certified)."""
import sys, pickle
sys.path.insert(0,'../cover')
from collections import Counter
from menu import roots2
from rulecert import build, Q, exc
R=build('rules.json',range(1,int(sys.argv[2]) if len(sys.argv)>2 else 13))
fails=pickle.load(open(sys.argv[1],'rb'))
def classify(n,i,parity):
    g=1<<i; out=Counter(); detail=[]
    for r0 in roots2(n%g,i):
        if parity=='even' and r0%2: continue
        k=r0
        while Q(k)<=n:
            r=n-Q(k); p=r/g**3; inwin=False
            for rule in R:
                if not (rule['lo']-1e-6<=p<=rule['hi']+1e-6): continue
                R0=sum(2*Q(x*g) for x in rule['c']); M=(r-R0)//g
                if (r-R0)%g or M<0 or M>min(rule['c'])**3*g*g: continue
                inwin=True
                if M%rule['mu']: out['DIV']+=1; continue
                m=M//rule['mu']
                if (rule['lam']*m)%rule['Kr'] not in rule['forced']: out['NOTFORCED']+=1; continue
                if exc(rule['f']*m): out['EXC']+=1; continue
                if m%rule['Kr'] not in rule['mcert']: out['UNDEC']+=1; detail.append((k,rule['src'],rule['mu'])); continue
                out['OK']+=1
            if not inwin: out['WINDOW']+=1
            k+=2*g
    return out,detail
for n in fails:
    i=1
    while 50*(1<<(i+1))**3<=n: i+=1
    print('n =',n,' n mod 4 =',n%4,' n mod 5 =',n%5,' n/g^3 =',round(n/(1<<i)**3,3))
    for di in tuple(range(int(sys.argv[3]),int(sys.argv[4])+1)) if len(sys.argv)>4 else (-2,-1,0,1,2):
        par=None if n%4==0 else 'even'
        c,d=classify(n,i+di,par)
        print(f'   scale g*2^{di}: {dict(c)}', ('UNDEC e.g. '+str(d[:2])) if d else '')
