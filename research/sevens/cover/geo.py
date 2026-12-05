import sys, time, pickle
from fractions import Fraction as Fr
import tree2
from tree2 import *
DCACHE={}
GST={'cells':0,'gfail':0,'dsig':0}
GFAILS=[]
def hasfail(t):
    if t[0]=='fail': return True
    if t[0]=='split': return any(hasfail(x) for x in t[2])
    return False
def sig(av,g,cs):
    return (g,cs,tuple(sorted((c[0],c[1],c[2],c[3],c[4][0],c[5]) for c in av)))
def dsolve_cached(av,g,cs):
    key=sig(av,g,cs)
    if key not in DCACHE:
        GST['dsig']+=1
        S=dict(Z=((0,0),(0,0)),ell=(0,2),a6=None,n3=None,rho=(None,None),cs=cs)
        tree2.DFAILS.clear()
        t=dsolve(av,S,g)
        DCACHE[key]=(t,hasfail(t))
    return DCACHE[key]
MIN=Fr(1,2**12)
def gsolve(G,depth=0):
    GST['cells']+=1
    lo,hi=Xint(G,2)
    if hi<=0 or lo>=32: return ('empty',)
    if lo<0 or hi>32: return gsplitX(G,2,depth)
    # integer parts must be fixed for all three roots
    for i in range(3):
        xl,xh=Xint(G,i)
        if int(xl)!=int(xh) and xh!=int(xh) or (xh-xl>=1):
            return gsplitX(G,i,depth)
    av,unc=avail(G)
    if av is None: return ('empty',)
    I=[int(Xint(G,i)[0]) for i in range(3)]
    cs=32*G['g']-sum(I)
    if cs not in (1,2):
        return ('empty',)
    t,bad=dsolve_cached(av,G['g'],cs)
    if not bad: return ('cell',G,sig(av,G['g'],cs))
    # refine geometry: bisect widest relative dim
    wT=(G['T'][1]-G['T'][0])/16; w0=G['X'][0][1]-G['X'][0][0]; w1=G['X'][1][1]-G['X'][1][0]
    if max(wT,w0,w1)<MIN:
        GST['gfail']+=1; GFAILS.append(G); return ('gfail',G)
    if wT>=max(w0,w1):
        a,b=G['T']; c=(a+b)/2
        return ('gsplit','T',[gsolve(dict(G,T=(a,c)),depth+1),gsolve(dict(G,T=(c,b)),depth+1)])
    return gsplitX(G,0 if w0>=w1 else 1,depth)
def gsplitX(G,i,depth):
    if i==2:  # X- straddles an integer: split the wider of X0, X+
        i=0 if G['X'][0][1]-G['X'][0][0]>=G['X'][1][1]-G['X'][1][0] else 1
    a,b=G['X'][i]
    # split at an integer if straddling one, else midpoint
    import math
    k=math.floor(a)+1
    c=Fr(k) if k<b else (a+b)/2
    X=list(G['X']); X1=list(X); X1[i]=(a,c); X2=list(X); X2[i]=(c,b)
    return ('gsplit',('X',i),[gsolve(dict(G,X=tuple(X1)),depth+1),gsolve(dict(G,X=tuple(X2)),depth+1)])
if __name__=='__main__':
    T1,T2=Fr(sys.argv[1]),Fr(sys.argv[2])
    t0=time.time(); res=[]
    for g in (1,2):
        for x0 in range(32):
            G=dict(T=(T1,T2),X=((Fr(x0),Fr(x0+1)),(Fr(0),Fr(32))),g=g)
            res.append(gsolve(G))
            print(g,x0,GST,'dnodes',tree2.DST,round(time.time()-t0,1),flush=True)
    pickle.dump((res,DCACHE),open(f'geo_{sys.argv[1]}_{sys.argv[2]}.pkl','wb'))
    print('DONE',GST,tree2.DST)
    for G in GFAILS[:5]: print('GFAIL',{k:(tuple(map(float,v)) if k=='T' else v) for k,v in G.items()})
