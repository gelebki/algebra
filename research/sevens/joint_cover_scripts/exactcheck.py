import sys
from evaln import *
from locrep import locrep_form
F=load()
def exact_opts(n):
    o=options(n,F,certified_only=False)
    return o,[z for z in o if locrep_form(z[1],z[4],2) and locrep_form(z[1],z[4],3)]
for s in sys.argv[1:]:
    n=int(s); o,ex=exact_opts(n)
    print(n,"window options",len(o),"certified",sum(z[5] for z in o),"exactly locally represented (=> represented, regular)",len(ex))
    for z in ex[:5]: print("   ",z)
