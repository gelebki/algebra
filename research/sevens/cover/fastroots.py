def sqrt2adic(x,K):
    """r with r^2 = x mod 2^K, x = 1 mod 8, r = 1 mod 4"""
    assert x%8==1
    r=1
    for k in range(3,K):
        if (r*r-x)%(2**(k+1)): r+=2**(k-1)
    r%=2**K
    if r%4!=1: r=(-r)%2**K
    return r
def roots_from_s(s,K):
    """roots of w^3-w=6n with even root 2s: (w0,wp,wm) mod 2^K, wp=1 mod 4"""
    R=sqrt2adic((1-3*s*s)%2**(K+2),K+2)
    a=(-s+R)%2**K; b=(-s-R)%2**K
    wp,wm=(a,b) if a%4==1 else (b,a)
    return (2*s)%2**K,wp,wm
if __name__=='__main__':
    from menu import Q
    import random
    for _ in range(5):
        s=random.randrange(0,2**40)*4; K=50
        w0,wp,wm=roots_from_s(s,K)
        n=Q(w0)
        print((Q(wp)-n)%2**(K-2)==0,(Q(wm)-n)%2**(K-2)==0,(w0+wp+wm)%2**K)
