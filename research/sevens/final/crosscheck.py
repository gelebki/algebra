from union import *
H=2**29
print('A j=0 covered:', cover(90*H**3+1, True)[:3])
print('B covered:', cover(2809616027319847939844921897, True)[:3])
# brute force cross-check on small n: every k, every g
import random
rng=random.Random(5); bad=0
for _ in range(300):
    n=rng.randrange(10**9, 10**11)
    brute=[]
    k=0
    while Q(k)<=n:
        r=n-Q(k)
        for g in range(2,40):
            G=2**g
            if G**3>2*n+10: break
            if rules(r,G): brute.append((k,g))
        k+=1
    fast=cover(n, True)
    if bool(brute)!=bool(fast) or len(brute)!=len(fast): bad+=1; print('MISMATCH',n,len(brute),len(fast)); 
print('brute vs fast mismatches:',bad)
