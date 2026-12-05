from intervals2 import *
import intervals as old
H=2**30
cls=[2137837048427698181359836785788,4021491305994704981952348843532,2784041027784245409005998191256]
for n in cls:
    for d in range(4):
        L,_=period(H,d)
        A=gaps(cover_class(n,H,d,lemmas=('A','B','L122'),forms=[(1,1,1),(1,2,2),(1,1,2)])[0],n,L,H)
        B=gaps(cover_class(n,H,d)[0],n,L,H)
        Bp=gaps(cover_class(n,H,d)[1],n,L,H)
        print(f"class {n} d={d} L=2^{L.bit_length()-1}..: old-menu definite gap length {sum(y-x for x,y,_ in A):.2f}; +L112+236 definite {sum(y-x for x,y,_ in B):.2f}, possible-union {sum(y-x for x,y,_ in Bp):.2f}")
