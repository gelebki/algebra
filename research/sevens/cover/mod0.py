import random, sys
from menu import *
a=12; H=2**a; random.seed(9)
def run(g,jl,N,label):
    f=0; minsucc=10**9; worst=None
    for _ in range(N):
        t=8**g*(8**random.random()); n=int(t*H**3); n+=(-n)%4
        d=candidates_all(n,H,None,detail=True,jlist=jl)
        s=sum(1 for c in d if c[3])
        if s==0: f+=1
        if s<minsucc: minsucc,worst=s,n
    print(f"{label}: g={g} j in {jl}: {f}/{N} fail, min #successful (j,form,w) = {minsucc} at n={worst} (t={worst/H**3:.3f})"); sys.stdout.flush()
run(2,[1,2,4,8],3000,"2-power multipliers only")
run(2,[1,2,3,4,6,8],3000,"3-smooth multipliers <=8")
run(3,[1,2,3,4,6,8,9,12,16],3000,"3-smooth multipliers <=16")
