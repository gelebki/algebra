# Row table for RowHyp: r = P z, P = H/16, 12H^3 <= r+2H <= 16H^3. For each row z mod 32, sample r and test
# every PROVED rule at every dyadic scale G | r (exact window, proved acceptance). Reasons recorded per failure.
import random, sys
sys.path.insert(0,'../strip')
from check2 import NotExc
def safe456(m):
    if m%2: return False
    M=3*m//2; return (M%4 in (0,3)) and NotExc(5*M)
PROVED={ # name: (centres, acceptance(m, G) ) -- acceptance includes any extra proved cap
 '111':((1,1,1),lambda m,G: NotExc(m) and m<=G*G),
 '112':((1,1,2),lambda m,G: NotExc(2*m) and m<=G*G),
 '122':((1,2,2),lambda m,G: NotExc(m) and m<=G*G),
 '123':((1,2,3),lambda m,G: NotExc(6*m) and (m<=G*G or (m%2==0 and m<=4*G*G))),
 '115':((1,1,5),lambda m,G: NotExc(5*m) and m<=G*G),
 '456':((4,5,6),lambda m,G: safe456(m) and m<=64*G*G),
 '225':((2,2,5),lambda m,G: m%8==7 and m<=8*G*G),
 '445':((4,4,5),lambda m,G: ((m%4==0 and NotExc(5*m)) or m%20==5 or m%36==9) and m<=64*G*G),
 '455':((4,5,5),lambda m,G: m%4==0 and m%5 in (0,1,4) and NotExc(m) and m<=64*G*G),
}
def rule_ok(r,G,name):
    c,acc=PROVED[name]; C3=sum(x**3 for x in c); C1=sum(c)
    if r%G: return False
    t=3*(r//G)-C3*G*G+C1
    if t%3 or t<0: return False
    return acc(t//3,G)
def covered(r,H):
    for a in range(-8,3):
        G=H*2**a if a>=0 else H//2**(-a)
        for name in PROVED:
            if rule_ok(r,G,name): return name,a
    return None
h=40; H=2**h; P=H//16; rng=random.Random(4)
for row in range(32):
    N=400; ok=0; used={}
    for _ in range(N):
        lo=(12*H**3-2*H)//P; hi=(16*H**3-2*H)//P
        z=rng.randrange(lo//32,hi//32)*32+row
        w=covered(P*z,H)
        if w: ok+=1; used[w]=used.get(w,0)+1
    print(row, 'v2=%d'%((row&-row).bit_length()-1 if row else 5), 'covered %.3f'%(ok/N), sorted(used.items(),key=lambda x:-x[1])[:3])
