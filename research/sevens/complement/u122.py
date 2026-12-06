"""m = 2 mod 8, N = m/2 = 1 mod 4: least |u| with N - 8u^2 a sum of two squares; test 16u^2 <= N (i.e. 2x^2 <= m)."""
import sys, numpy as np
from math import isqrt
M=int(sys.argv[1]); NM=M//2
sos=np.zeros(NM+1,bool)
for a in range(isqrt(NM)+1):
    b=np.arange(a,isqrt(NM-a*a)+1); sos[a*a+b*b]=True
fail=[]; easy=0; hard=0; worst=(0,None); none=[]
for N in range(1,NM+1,4):
    u=0
    while 8*u*u<=N and not sos[N-8*u*u]: u+=1
    if 8*u*u>N: none.append(N); continue
    if u==0: easy+=1; continue
    hard+=1
    r=16*u*u/N
    if r>worst[0]: worst=(r,N,u)
    if 16*u*u>N: fail.append((N,u))
print(f'm<= {M}: eligible {easy+hard+len(none)}, u=0 {easy}, u>0 {hard}, no u at all {len(none)} {none[:10]}')
print('failures of 16u^2 <= N (N, least u):',len(fail),fail[:20])
print('worst ratio 16u^2/N:',worst)
def sqfree_part(N):
    s=1; n=N; p=2
    while p*p<=n:
        while n%(p*p)==0: n//=p*p; s*=p
        p+=1
    return n,s
print('failures with square factors removed (core, square):',[(N,sqfree_part(N)) for N,u in fail[:20]])
