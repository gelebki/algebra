import sys, time, pickle, signal
from fractions import Fraction as Fr
import tree3
from tree3 import *
DCACHE={}; GST={'cells':0,'gfail':0,'dsig':0}; GFAILS=[]
DBUDGET=2000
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
ALLOWED=[None]
ALLOWED_RULES=[None]
def avail3(G):
    X=Xs(G)
    if X is None: return None
    T1,T2=G['T']; out=[]
    for i in range(3):
        xl,xh=X[i]; I=G['I'][i]; fl=xl-I; fh=xh-I
        for e,f in (ALLOWED[0] if ALLOWED[0] is not None else CENTRES):
            d=1 if i==0 else 0; ed=e+d; j=Fr(2)**e*3**f
            if ed>=0:
                D=Fr(2)**ed; base=I%(2**ed); beta=0; fl2,fh2=fl,fh
            else:
                P=2**(-ed); D=Fr(1,P)
                beta=int(fl*P)
                if fh>Fr(beta+1,P): continue          # box straddles a 1/P boundary
                base=0; fl2,fh2=fl-beta*D,fh-beta*D
            for F in FORMS:
                gF=Fr(sum(c**3 for c in F),3)
                for rule in RL[F]:
                    if ALLOWED_RULES[0] is not None and rule[0] not in ALLOWED_RULES[0]: continue
                    if f>=3 and rule[0] in ('B111','F236'): continue     # would need w mod 243
                    lam=rule[2]; k=0
                    while True:
                        Wl=fl2+base+k*D; Wh=fh2+base+k*D
                        if Wl**3/6>T2-gF*j**3+EPS: break
                        if (Wh**3/6<=T1-gF*j**3-EPS) and (Wl**3/6>=T2-(gF+lam)*j**3+EPS):
                            out.append((e,f,F,i,k,rule,I,beta))
                        k+=1
    return out
def sig(av,g,cs): return (g,cs,tuple(sorted((c[0],c[1],c[2],c[3],c[4],c[5][0],c[6],c[7]) for c in av)))
def dsolve_cached(av,g,cs):
    key=sig(av,g,cs)
    if key not in DCACHE:
        GST['dsig']+=1
        tree3.BUD[0]=tree3.DST['nodes']+DBUDGET
        try:
            t=dsolve(av,root_state(),g,cs); DCACHE[key]=(t,hasfail(t))
        except Budget: DCACHE[key]=(None,True)
        tree3.BUD[0]=10**18
    return DCACHE[key]
MIN=Fr(1,2**11)
def gsolve(G,depth=0):
    GST['cells']+=1
    av=avail3(G)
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
