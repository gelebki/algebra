from abctest import *
import random
def L122(m,h):
    """(1,2,2) bounded: m = x^2+2y^2+2z^2, |x|<=h, |y|,|z|<=2h.  [paper lemma, see report]"""
    if not three_sq(m): return False
    if m%4 in (0,3): return m<=3*h*h
    return m%3!=1 and 2*m<=3*h*h
def L111(m,h): return m%3!=1 and 5*m<=6*h*h and three_sq(m)
if __name__=="__main__":
    random.seed(1); bad=0; tested=0
    for _ in range(4000):
        h=random.randrange(5,120); m=random.randrange(0,4*h*h)
        if L122(m,h):
            tested+=1
            if not bounded_search((1,2,2),m,h): bad+=1; print("L122 counterexample",m,h)
        if L111(m,h):
            if not bounded_search((1,1,1),m,h): print("L111 counterexample",m,h)
    print("L122 checked on",tested,"cases; counterexamples:",bad)

def rule112(m):
    k=m
    while k>0 and k%4==0: k//=4
    return k%16!=14
def L112(m,h):
    """(1,1,2) bounded, m even: m = x^2+y^2+2z^2, |x|,|y|<=h, |z|<=2h when m even, m != 4^e(16l+14), 2m <= 3h^2. [paper]"""
    return m%2==0 and rule112(m) and 2*m<=3*h*h
