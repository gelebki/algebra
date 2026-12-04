import random, sys
from evaln import *
F=load()
random.seed(int(sys.argv[1])); tested=0
for i in range(int(sys.argv[2])):
    n=random.randrange(10**12,10**int(sys.argv[3]))
    o=options(n,F)
    assert o, ("no certified option",n)
    # use the option with the smallest K (cheapest search)
    opt=min(o,key=lambda z:z[4])
    args=build7(n,opt)
    assert args is not None, ("certified K not represented!",n,opt)
    assert len(args)==7 and all(a>=-1 for a in args)
    assert sum(Q(a) for a in args)==n
    tested+=1
print("OK",tested)
