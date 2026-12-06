# The Step-2 selection on an actual n: dyadic H with 769H^3 <= 64n < 8*769H^3, selector mod P=H/16,
# last k_j with Q(k_j) <= n - 12H^3 + 2H; report row z mod 32 of r = n - Q(k).
import random
def Q(k): return (k**3-k)//6
B=600034713267865034226469569
def select(n):
    h=0
    while 64*n>=6152*8**h: h+=1
    H=2**h; P=H//16; assert 769*H**3<=64*n<6152*H**3 and h>=28
    u=0; b=1
    while b<P:
        if (Q(2*u)-n)%(2*b): u+=b
        b*=2
    k=2*u
    while Q(k+2*P)<=n-12*H**3+2*H: k+=2*P
    r=n-Q(k); assert r%P==0 and 12*H**3<=r+2*H<=16*H**3
    return h,k,r,(r//P)%32
rng=random.Random(8); rows={}
for _ in range(20000):
    n=rng.randrange(B+1,8*B)
    rows.setdefault(select(n)[3],[]).append(n)
print({r:len(v) for r,v in sorted(rows.items())})
n=rows[1][0]; h,k,r,row=select(n); print('first surviving family member: n =',n,'h =',h,'k =',k,'r/P =',r//2**(h-4),'row',row)
