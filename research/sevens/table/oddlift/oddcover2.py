"""Sufficient cover (fast version of oddcover.py: the size test is independent of the class, so size-valid shot lists
are computed once per tau-cell; mu-sets are bitmasks).  Same model and same exact rational size bounds.
Usage: oddcover2.py E maxI maxdepth [signs]   signs = '+', '-', or '+-' (each sign tried alone)."""
import sys
from fractions import Fraction as Fr
from rows import rows, good_classes
E=int(sys.argv[1]); maxI=int(sys.argv[2]); maxdepth=int(sys.argv[3]); SIGNS=sys.argv[4] if len(sys.argv)>4 else '+-'
MODE=2**E; inv3=pow(3,-1,MODE); FULL=(1<<MODE)-1
nu_lo=Fr(17,16)-Fr(1,409600); nu_hi=Fr(17,16)+Fr(1,409600); delta=Fr(1,1000)
ROWS=rows(3)
for r in ROWS: r['G']=good_classes(r['P'],E)
Q=lambda x:(x**3-x)//6
def roots(nmod,bits):
    out={}
    for s in (1,-1):
        P=lambda v:(8*v**3+s*6*v*v+v)//3
        v=0
        for b in range(bits-2):
            if (P(v)-nmod//4)%(1<<(b+1)): v+=1<<b
        out[s]=(4*v+s)%(1<<bits)
    return out
SHOTCACHE={}
def valid_shots(t1,t2):
    key=(t1,t2)
    if key in SHOTCACHE: return SHOTCACHE[key]
    out=[]
    for i in range(maxI+1):
        q=int(t1*2**i); f1=t1*2**i-q; f2=t2*2**i-q
        for m in range(0,80):
            r1=f1+m; r2=f2+m
            if r1**3/6>8**i*nu_hi+1: break
            for ri,row in enumerate(ROWS):
                W=row['m']**3; A=Fr(row['A'],3)
                gmin=8**i*nu_lo-A-r2**3/6; gmax=8**i*nu_hi-A-r1**3/6
                if gmin>=0 and gmax<=W-delta: out.append((i,ri,m-q))
    SHOTCACHE[key]=out; return out
MASKCACHE={}
def goodmask(i,ri,c):
    key=(i,ri,c)
    if key not in MASKCACHE:
        G=ROWS[ri]['G']; MASKCACHE[key]=sum(1<<mu for mu in range(MODE) if (2**i*mu+c)%MODE in G)
    return MASKCACHE[key]
def cover_sign(a):
    holes=[]; w=((3*a*a-1)//2)%MODE
    def rec(t1,t2,depth,unc):
        for (i,ri,mp) in valid_shots(t1,t2):
            c=(-inv3*mp*w+inv3*ROWS[ri]['B'])%MODE
            unc&=~goodmask(i,ri,c)
            if not unc: return
        if depth>=maxdepth: holes.append(((t1,t2),unc)); return
        mid=(t1+t2)/2; rec(t1,mid,depth+1,unc); rec(mid,t2,depth+1,unc)
    L=2**maxI
    for c in range(L): rec(Fr(c,L),Fr(c+1,L),0,FULL)
    return holes
if __name__=="__main__":
    res={}
    cache={}
    for jj in range(512):
        r0c=88+1728*jj; nmod=Q(r0c)%2**14; assert nmod%4==0
        rt=roots(nmod,E+3)
        for s in (1,-1):
            if (s==1 and '+' not in SIGNS) or (s==-1 and '-' not in SIGNS): continue
            a=rt[s]%2**(E+1)
            if (s,a) not in cache: cache[(s,a)]=cover_sign(a)
            res.setdefault(jj,{})[s]=cache[(s,a)]
    nc=0
    for jj,d in res.items():
        ok=any(len(h)==0 for h in d.values()); nc+=ok
    print(f"E={E} maxI={maxI} depth={maxdepth} signs={SIGNS}: distinct root classes {len(cache)}; r0 classes certified {nc}/512")
    for (s,a),h in sorted(cache.items()):
        tot=sum(bin(u).count('1') for _,u in h)
        if h: print(f"  sign {s:+d} a={a}: {len(h)} uncovered cells, {tot} (cell,mu) pairs; first: {[(float(c[0]),float(c[1]),[mu for mu in range(MODE) if u>>mu&1][:8]) for c,u in h[:3]]}")
    import pickle; pickle.dump({k:(len(v),) for k,v in cache.items()},open(f'oddcover2_E{E}_I{maxI}_d{maxdepth}.pkl','wb'))
