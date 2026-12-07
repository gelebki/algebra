"""Relaxations of the dyadic equal-centre family, tested on its misses (f0_misses.txt).
 F0   : h = 2^e, b even                          (dy.c baseline)
 F1   : h = 2^e, b any parity                    (odd b)
 F2   : any h >= 1, a, b any                     (non-dyadic centre)
 F3c  : centres h and c*h (h = 2^e), c in {2,3}: n = 2Q(h) + 2Q(ch) + h(s^2 + c t^2) + Q(a) + Q(b),
        |s| <= h, |t| <= ch   (weighted binary form s^2 + c t^2)
 Each entry is the first witness found, or '-'."""
import sys, math
def Q(x): return (x**3-x)//6
def isq(r): t=math.isqrt(r); return t if t*t==r else -1
def box(M,c,hs,ht):
    for t in range(0,ht+1):
        r=M-c*t*t
        if r<0: break
        s=isq(r)
        if 0<=s<=hs: return (s,t)
    return None
def fam(n,hlist,c,bstep):
    for h in hlist:
        base=n-2*Q(h)-2*Q(c*h)
        if base<0: continue
        a=0
        while Q(a)<=base:
            b=0
            while Q(a)+Q(b)<=base:
                rem=base-Q(a)-Q(b)
                if rem%h==0:
                    w=box(rem//h,c,h,c*h)
                    if w: return (h,a,b)+w
                b+=bstep
            a+=1
    return None
for line in (l for l in open(sys.argv[1]) if not l.startswith("#")):
    n=int(line)
    dy=[1<<e for e in range(0,20) if 4*Q(1<<e)<=n]
    anyh=[h for h in range(1,400) if 4*Q(h)<=n]
    res=[fam(n,dy,1,2),fam(n,dy,1,1),fam(n,anyh,1,1),fam(n,dy,2,1),fam(n,dy,3,1)]
    print(n," | ".join(str(r) if r else "-" for r in res))
