"""Pure 2-power centres h = 2^b (b = a+e), all rules from rules.RULES. Exact."""
from menu import Q, roots2
from rules import RULES, accepts
FORMS=[(1,1,1),(1,2,2),(1,1,2),(2,3,6)]
def cands(n,a,E=(0,1,2,3,4),forms=FORMS,first=False):
    out=[]
    for e in E:
        b=a+e; h=2**b; R=roots2(n%h,b)
        for F in forms:
            C=sum(2*Q(c*h) for c in F); top=n-C
            if top<0: continue
            lam=max(r[2] for r in RULES if r[1]==F)
            for r in R:
                w=r
                while Q(w)<=top:
                    M=top-Q(w)
                    if M%h==0:
                        m=M//h
                        if m*lam.denominator<=lam.numerator*h*h:
                            acc=accepts(F,m,h)
                            if acc:
                                out.append((e,F,w,m,acc))
                                if first: return out
                    w+=2*h
    return out
