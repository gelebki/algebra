"""A/B/C comparison on exactly the same H, J, forms, all root branches.
A: 0<=m<=cmin^3 h^2 + form criterion (old certificate)
B: A, or [F=(1,1,1), m%3!=1, 5m<=6h^2, m three-square]   (6/5 lemma, Lean: bounded_three_sq)
C: necessary for any box witness: h | n-C-Q(w), 0<=m<=(sum c^3) h^2, form criterion (unrestricted)
w generated over C's FULL window."""
from menu import *
from math import isqrt
def three_sq(m):
    if m<0: return False
    k=m
    while k%4==0 and k>0: k//=4
    return k%8!=7
def abc(n,H,J,jlist=None):
    a=H.bit_length()-1; RT={}; rows=[]
    for j in (jlist or smooth3(J)):
        e=v2(j)
        if e not in RT: RT[e]=roots2(n%(2**(a+e)),a+e)
        step=2**(a+e+1); h=j*H
        for F in FORMS:
            C=sum(2*Q(c*h) for c in F); cm=min(F); S3=sum(c**3 for c in F); top=n-C
            if top<0: continue
            lo=top-S3*h**3
            wmin=icbrt(6*lo) if lo>0 else 0; wmax=icbrt(6*top)+2
            for r in RT[e]:
                k=max(0,(wmin-r)//step)
                while True:
                    w=r+k*step
                    if w>wmax: break
                    M=top-Q(w)
                    if 0<=M<=S3*h**3 and M%h==0:
                        m=M//h; rc=rep(F,m)
                        A= rc and m<=cm**3*h*h
                        B= A or (F==(1,1,1) and m%3!=1 and 5*m<=6*h*h and three_sq(m))
                        rows.append(dict(j=j,F=F,w=w,m=m,r=m/h/h,A=A,B=B,C=rc,h=h))
                    k+=1
    return rows
def bounded_search(F,m,h,limit=4*10**7):
    """exact: does m = sum c_i x_i^2 with |x_i| <= c_i h ?  returns witness, False, or None (too big)"""
    c1,c2,c3=F
    if F==(1,1,1) or F==(1,2,2) or F==(1,1,2):
        # iterate x3 (largest coefficient last), then x2, solve x1
        cnt=0
        for x3 in range(min(c3*h,isqrt(m//c3)),-1,-1):
            r3=m-c3*x3*x3
            for x2 in range(min(c2*h,isqrt(r3//c2)),-1,-1):
                r2=r3-c2*x2*x2
                if r2%c1==0:
                    q=r2//c1; x1=isqrt(q)
                    if x1*x1==q and x1<=c1*h: return (x1,x2,x3)
                cnt+=1
                if cnt>limit: return None
                if c1*h*h < r2: break   # remaining x1 too large for smaller x2
        return False
def summarize(name,n,H,J,jlist=None,search=True):
    rows=abc(n,H,J,jlist)
    nA=sum(r['A'] for r in rows); nB=sum(r['B'] for r in rows); nC=sum(r['C'] for r in rows)
    print(f"{name}: n={n} (n mod 4={n%4}) H=2^{H.bit_length()-1} J={J}:  #pass A={nA}  B={nB}  C={nC}  (C-window candidates: {len(rows)})")
    for r in rows:
        if r['C'] and not r['A']:
            tag='B' if r['B'] else 'C-only'
            k=r['m']
            while k%4==0 and k>0: k//=4
            extra=''
            if search and not r['B']:
                ws=bounded_search(r['F'],r['m'],r['h'])
                extra=f" bounded search: {'witness '+str(ws) if ws else ('NONE (impossible)' if ws is False else 'unresolved')}"
            print(f"   {tag}: j={r['j']} F={r['F']} m/h^2={r['r']:.4f} m mod 3={r['m']%3} reduced class mod 8={k%8}{extra}")
    return rows

def verify(n,F,h,w,x):
    """check the 7 indices are >=0 and their Q-sum is n"""
    idx=[w]
    for c,xi in zip(F,x): idx+= [c*h+xi, c*h-xi]
    return min(idx)>=0 and sum(Q(t) for t in idx)==n
def status(n,H,J,jlist=None,limit=2*10**6,stop_at_first=True):
    """returns ('A'|'B'|'W'(witness)|'U'(C passes, unresolved)|'X'(fails C)), detail"""
    rows=abc(n,H,J,jlist)
    if any(r['A'] for r in rows): return 'A',None
    if any(r['B'] for r in rows): return 'B',None
    cs=[r for r in rows if r['C']]
    if not cs: return 'X',None
    cs.sort(key=lambda r:r['r'])   # smallest m/h^2 first: easiest
    for r in cs:
        ws=bounded_search(r['F'],r['m'],r['h'],limit)
        if ws:
            assert verify(n,r['F'],r['h'],r['w'],ws)
            return 'W',(r['j'],r['F'],round(r['r'],4),ws)
    return 'U',len(cs)
