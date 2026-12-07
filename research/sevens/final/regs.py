# Exact checks of regressions A and B.
def Q(k): return (k**3-k)//6
def NotExc(N):
    if N==0: return True
    while N%4==0: N//=4
    return N%8!=7
H=2**29
# --- A: misses rows 0/16 at every h>=28 ---
def a_n(j): return 90*H**3+1+32*H*j
J=H*H//32
# endpoint candidate checks for G=H/2 (k=8H+2, 9H+2) and G=H (k=6H+2, 8H+2)
for name,n in (('lo',89*H**3+1),('hi',91*H**3+1)):
    for G,ks in ((H//2,(8*H+2,9*H+2)),(H,(6*H+2,8*H+2))):
        out=[]
        for k in ks:
            r=n-Q(k); out.append((k//H if k>2 else k, 'r+2G/G^3=%.3f'%((r+2*G)/G**3)))
        print(name,'G=H/2' if G<H else 'G=H',out)
# odd k: Q(odd) mod 4
print('Q(odd) mod 4 set:',sorted({Q(k)%4 for k in range(1,200,2)}))
# eligible even k: Q(2u)==1 mod G  <=> u==1 mod G (sample G=2^10)
G=2**10; print('u with Q(2u)=1 mod 2^10 in [0,4G):',[u for u in range(4*G) if (Q(2*u)-1)%G==0])
# --- A: seven terms at C=4H, k=2 ---
C=4*H; ok=True
for j in (-J,-J+12345,0,J//3,J):
    n=a_n(j); r=n-1; assert r%C==0; m=r//C-C*C+1
    assert m==13*H*H//2+8*j+1 and 0<=m<=C*C and m%8==1 and NotExc(m)
    assert r==C**3-C+C*m
print('A seven construction ok at sample j incl. endpoints; J =',J)
idx=[13*H//2,3*H//2,9*H//2,7*H//2,4*H+1,4*H-1,2]
print('A j=0 indices sum ok:',sum(Q(t) for t in idx)==a_n(0))
# --- B ---
n=2809616027319847939844921897; h=29; H=2**h; P=H//16
for k in (1744546514,1274784466):
    r=n-Q(k); print('k',k,'r%P',r%P,'row z mod 32 =',(r//P)%32,'window (r+2H)/H^3=%.4f'%((r+2*H)/H**3))
idxB=[1274784466,851006076,222735748,1792336450,355147198,1610612753,1610612719]
print('B sum ok:',sum(Q(t) for t in idxB)==n)
