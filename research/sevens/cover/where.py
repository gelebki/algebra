import random, math, sys
from menu import *
a=12; H=2**a; g=3; jl=smooth3(16); random.seed(21)
fails=[]; N=150000
for _ in range(N):
    t=8**g*(8**random.random()); n=int(t*H**3); n+=(-n)%4
    if not candidates_all(n,H,None,jlist=jl): fails.append(n)
fr=sorted((math.log(n/H**3,8)-g) for n in fails)
print(f"{len(fails)}/{N} failures; fractional log_8 t of failures:", [round(x,3) for x in fr])
n=fails[0]
print("kill list for n =",n,"t =",n/H**3)
for c in candidates_all(n,H,None,detail=True,jlist=jl):
    j,F,w,res=c; m=(n-sum(2*Q(x*j*H) for x in F)-Q(w))//(j*H)
    v=0;k=m
    while k%4==0 and k>0: k//=4; v+=1
    print(f"  j={j:2d} F={F} w/H={w/H:7.3f} (w mod 4={w%4}) m={m}  m/4^{v} mod 16 = {k%16}  represented={res}")
