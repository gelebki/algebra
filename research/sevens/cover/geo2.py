import sys, time, pickle
from fractions import Fraction as Fr
import tree2
from tree2 import *
DCACHE={}
class Budget(Exception): pass
BUD=[0]; DBUDGET=600
_orig=tree2.dsolve
def bdsolve(cs_list,S,g,depth=0):
    if tree2.DST['nodes']>BUD[0]: raise Budget
    return _orig(cs_list,S,g,depth)
tree2.dsolve=bdsolve
GST={'cells':0,'gfail':0,'dsig':0}
GFAILS=[]
def hasfail(t):
    if t[0]=='fail': return True
    if t[0]=='split': return any(hasfail(x) for x in t[2])
    return False
def Xs(G):
    (a0,b0),(ap,bp)=G['f']; cs=G['cs']
    fm=(max(Fr(0),cs-b0-bp),min(Fr(1),cs-a0-ap))
    if fm[0]>fm[1] or fm[1]<=0 or fm[0]>=1: return None
    I=G['I']
    return [(I[0]+a0,I[0]+b0),(I[1]+ap,I[1]+bp),(I[2]+fm[0],I[2]+fm[1])]
def avail2(G):
    X=Xs(G)
    if X is None: return None
    T1,T2=G['T']; out=[]
    for i in range(3):
        xl,xh=X[i]; I=G['I'][i]
        for e in range(5):
            d=1 if i==0 else 0; D=2**(e+d); j=2**e
            for F in FORMS:
                gF=Fr(sum(c**3 for c in F),3)
                base=I%D
                for rule in RL[F]:
                    lam=rule[2]; k=0
                    while True:
                        Wl=xl-I+base+k*D; Wh=xh-I+base+k*D
                        if Wl**3/6>T2-gF*j**3+EPS: break
                        if (Wh**3/6<=T1-gF*j**3-EPS) and (Wl**3/6>=T2-(gF+lam)*j**3+EPS):
                            out.append((e,F,i,k,rule,I))
                        k+=1
    return out
def sig(av,g,cs):
    return (g,cs,tuple(sorted((c[0],c[1],c[2],c[3],c[4][0],c[5]) for c in av)))
def dsolve_cached(av,g,cs):
    key=sig(av,g,cs)
    if key not in DCACHE:
        GST['dsig']+=1
        S=dict(Z=((0,0),(0,0)),ell=(0,2),a6=None,n3=None,rho=(None,None),cs=cs)
        base=tree2.DST['nodes']; BUD[0]=base+DBUDGET
        try:
            t=bdsolve(av,S,g); DCACHE[key]=(t,hasfail(t))
        except Budget:
            DCACHE[key]=(None,True)
    return DCACHE[key]
MIN=Fr(1,2**10)
def gsolve(G,depth=0):
    GST['cells']+=1
    av=avail2(G)
    if av is None: return ('empty',)
    t,bad=dsolve_cached(av,G['g'],G['cs'])
    if not bad: return ('cell',sig(av,G['g'],G['cs']))
    wT=(G['T'][1]-G['T'][0])/16; (a0,b0),(ap,bp)=G['f']; w0=b0-a0; w1=bp-ap
    if max(wT,w0,w1)<MIN:
        GST['gfail']+=1; GFAILS.append(G); return ('gfail',G)
    if wT>=max(w0,w1):
        a,b=G['T']; c=(a+b)/2
        return ('gsplit','T',[gsolve(dict(G,T=(a,c)),depth+1),gsolve(dict(G,T=(c,b)),depth+1)])
    i=0 if w0>=w1 else 1
    a,b=G['f'][i]; c=(a+b)/2
    f1=list(G['f']); f1[i]=(a,c); f2=list(G['f']); f2[i]=(c,b)
    return ('gsplit',('f',i),[gsolve(dict(G,f=tuple(f1)),depth+1),gsolve(dict(G,f=tuple(f2)),depth+1)])
def roots_cells(T1,T2):
    for g in (1,2):
        for cs in (1,2):
            for I0 in range(32):
                for Ip in range(32):
                    Im=32*g-cs-I0-Ip
                    if 0<=Im<=31:
                        yield dict(T=(T1,T2),f=((Fr(0),Fr(1)),(Fr(0),Fr(1))),g=g,cs=cs,I=(I0,Ip,Im))
if __name__=='__main__':
    T1,T2=Fr(sys.argv[1]),Fr(sys.argv[2])
    t0=time.time(); res=[]; c=0
    for G in roots_cells(T1,T2):
        res.append((G,gsolve(G))); c+=1
        if c%100==0: print(c,GST,'dnodes',tree2.DST,round(time.time()-t0,1),flush=True)
    pickle.dump((res,DCACHE),open(f'geo2_{sys.argv[1]}_{sys.argv[2]}.pkl','wb'))
    print('DONE',c,GST,tree2.DST,round(time.time()-t0,1))
    for G in GFAILS[:8]: print('GFAIL',G)
