from classes import *
G0=[[5,0,0],[0,16,0],[0,0,16]]
reps,auts,s,edges=classify(G0)
def find(G):
    t=theta(G)
    for i,R in enumerate(reps):
        if theta(R)==t and pari.qfisom(M(R),M(G))!=0: return i
for p in (3,7,11,19,13,17,29,41,5*0+37):
    tab={}
    for i,R in enumerate(reps):
        tab[i]=sorted(set(find(N) for N in neighbours(R,p)))
    print(f"p={p:2d} (p mod 8 = {p%8}): neighbour classes", tab)
