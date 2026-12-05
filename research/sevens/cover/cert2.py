"""Generalised exact checker (baseline menu.py/abctest.py untouched).
Forms and certificates (lambda = max m/h^2 allowed):
  (1,1,1): A  m<=h^2, 3sq            | B   m<=6/5 h^2, 3sq, m%3!=1        (Lean: bounded_three_sq)
  (1,2,2): A  m<=h^2, 3sq            | L122 (paper): m%4 in{0,3}: m<=3h^2 ; m%4 in {1,2}, m%3!=1: 2m<=3h^2
  (1,1,2): A  m<=h^2, rule112        | L112 (paper): m even, rule112, 2m<=3h^2
  (2,3,6): F236 m<=8h^2, 3sq, m%3!=1  (Lean: seven_of_236)
mode 'paper': 3sq = Legendre criterion.  mode 'formal': only certificates already in Lean, and 3sq only when m%8==3
(Lean: three_sq_of_mod_eight); A for (1,1,1) is formal-ready via seven_of_three_centres (any 3sq rep is bounded)."""
from menu import Q, icbrt, smooth3, roots2, v2
from classify import good
FORMS2=[(1,1,1),(1,2,2),(1,1,2),(2,3,6)]
def certify(F,m,h,mode='paper',lemmas=('A','B','L122','L112','F236')):
    if m<0: return False
    h2=h*h
    if mode=='formal':
        if m%8!=3: return False
        if F==(1,1,1): return m<=h2 or (m%3!=1 and 5*m<=6*h2)
        if F==(2,3,6): return m%3!=1 and m<=8*h2
        return False
    s3=good(m,'s3'); s112=good(m,'s112')
    if F==(1,1,1):
        return s3 and (('A' in lemmas and m<=h2) or ('B' in lemmas and m%3!=1 and 5*m<=6*h2))
    if F==(1,2,2):
        if not s3: return False
        if 'A' in lemmas and m<=h2: return True
        if 'L122a' in lemmas: return (m%4 in (0,3) and m<=3*h2)
        if 'L122' in lemmas: return (m%4 in (0,3) and m<=3*h2) or (m%4 in (1,2) and m%3!=1 and 2*m<=3*h2)
        return False
    if F==(1,1,2):
        if not s112: return False
        return ('A' in lemmas and m<=h2) or ('L112' in lemmas and m%2==0 and 2*m<=3*h2)
    if F==(2,3,6):
        return 'F236' in lemmas and s3 and m%3!=1 and m<=8*h2
def necessary(F,m,h):
    if m<0 or m>sum(c**3 for c in F)*h*h: return False
    if F==(1,1,2): return good(m,'s112')
    if F==(2,3,6): return good(m,'s3') and m%3!=1
    return good(m,'s3')
def candidates(n,H,J,forms=FORMS2,detail=False,mode='paper',lemmas=('A','B','L122','L112','F236')):
    a=H.bit_length()-1; RT={}; out=[]
    for j in smooth3(J):
        e=v2(j)
        if e not in RT: RT[e]=roots2(n%(2**(a+e)),a+e)
        step=2**(a+e+1); h=j*H
        for F in forms:
            if F==(2,3,6):
                # admissibility: Q(w) = n - C mod h ; C as computed
                pass
            C=sum(2*Q(c*h) for c in F); S3=sum(c**3 for c in F); top=n-C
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
                        m=M//h; ok=certify(F,m,h,mode,lemmas)
                        if ok and not detail: return True
                        if detail: out.append(dict(j=j,F=F,w=w,m=m,h=h,ok=ok,C=necessary(F,m,h)))
                    k+=1
    return out if detail else False
def with_depth(n,H,d,**kw):
    return candidates(n,H>>d,16*2**d,**kw)
