# Interval extension (as in SevenBridge.extend): if every r <= X is a sum of s, then every n <= X + Q(k) is a
# sum of s+1, where k is the largest index with Q(k+1) - Q(k) = k(k+1)/2 <= X+1 (gaps between consecutive Q).
import math
def Q(k): return (k**3-k)//6
def ext(X):
    k=math.isqrt(2*X)+2
    while k*(k+1)//2 > X+1: k-=1
    return X+Q(k)
def chain(name, s, X, upto=7):
    out=[(s,X)]
    while s<upto:
        X=ext(X); s+=1; out.append((s,X))
    print(name, '  '.join('%d terms <= %.3e (e^%.1f)'%(t,v,math.log(v)) for t,v in out))
chain('Lean base (4 terms to 248019763):',4,248019763)
chain('Chou-Deng 1997 (4 terms to 4e10):  ',4,4*10**10)
chain('2024 paper (5 terms to 4.71e20):   ',5,471*10**18)
print('Brady-type ternary threshold e^(6.6e6) = 10^%.0f'%(6.6e6/math.log(10)))
