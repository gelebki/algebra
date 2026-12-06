import sys
from mix import *
for i,n in [(8,3209782758),(10,218188836558),(12,13865864127523),(16,56483119095205962),(20,233405463502471701453)]:
    D=2**i; assert survivor(n,D,i)
    w=None
    for U in (12,40,120,400):
        w=mixed(n,D,i,J=10,BETA=range(1,20),UMAX=U)
        if w: break
    if w:
        k,h,b,d,y,u=w; assert n-Q(k)==h**3-h+h*(2*b*b+2*u*u+2*d*d+y*y)+4*b*u*d and b<=h and y<=h and abs(u-d)<=h-b and abs(u+d)<=h+b
        print(i,n,'k,h,b,d,y,u =',w, 'n-Q(k) mod 5 =',(n-Q(k))%5, '4bud mod 5 =',(4*b*u*d)%5)
    else: print(i,n,'not found')
    sys.stdout.flush()
