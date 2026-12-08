"""Inscribed axis-aligned grid rectangles from certified tilt coordinates."""
import sys
a,b=map(int,sys.argv[1:3]) # tau = a * nu - b * rho
D=32768
for f in sys.argv[3:]:
    for line in open(f):
        fs=line.split()
        if len(fs)!=6 or fs[0]!='C':
            continue
        x,y,L,U,d=map(int,fs[1:])
        assert d==D and 0<=x<y<=2*D and L<U
        s=max(1,min(16,(U-L)//(64*a)))
        for x0 in range(x,y,s):
            y0=min(y,x0+s)
            low=max(D,-(-(L+b*y0)//a))
            high=min(8*D,(U+b*x0)//a)
            if low<high:
                print('C',x0,y0,low,high,D)
