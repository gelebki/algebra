"""Centre h=2^b (b=a+3), form (1,1,1), rule A111 only: m=(n-6Q(h)-Q(w))/h, need 0<=m<=h^2, NotExc m."""
from menu import Q, roots2
from rules import notexc
def points(n,b):
    h=2**b; top=n-6*Q(h); out=[]
    for r in roots2(n%h,b):          # roots mod 2^(b+1) of Q(w)=n mod 2^b
        step=2*h
        w=r
        while Q(w)<=top:
            M=top-Q(w)
            if M%h==0: out.append((w,M//h))
            w+=step
    return out
def ok(n,b):
    h=2**b
    return any(m<=h*h and notexc(m) for w,m in points(n,b))
