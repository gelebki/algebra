"""Point checker driven by rules.RULES (exactly the Lean-exported theorems)."""
from menu import Q, icbrt, smooth3, roots2, v2
from rules import RULES, FORMS, accepts
def cands(n,H,J=16,forms=FORMS,stop=False):
    a=H.bit_length()-1; RT={}; out=[]
    for j in smooth3(J):
        e=v2(j)
        if e not in RT: RT[e]=roots2(n%(2**(a+e)),a+e)
        step=2**(a+e+1); h=j*H
        for F in forms:
            C=sum(2*Q(c*h) for c in F); top=n-C
            lam=max(r[2] for r in RULES if r[1]==F)
            if top<0: continue
            lo=top-int(lam*h**3)-1
            wmin=icbrt(6*lo) if lo>0 else 0; wmax=icbrt(6*top)+2
            for r in RT[e]:
                k=max(0,(wmin-r)//step)
                while True:
                    w=r+k*step
                    if w>wmax: break
                    M=top-Q(w)
                    if M>=0 and M%h==0:
                        m=M//h; acc=accepts(F,m,h)
                        if acc:
                            out.append(dict(j=j,F=F,w=w,m=m,h=h,rules=acc,branch='even' if w%2==0 else ('odd1' if w%4==1 else 'odd3')))
                            if stop: return out
                    k+=1
    return out
