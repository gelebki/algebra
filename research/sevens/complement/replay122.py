import json, sys
from pilot import tet, mval, find_t, nonexc
def rule_hits(n,i,test):
    g=2**i; D=g//4; t=find_t(n,D,i-2)
    for j in range(64):
        k=2*(t+j*D); r=n-tet(k)
        if r<=0: break
        for dd in range(5):
            H=D<<dd; m=mval(r,H,(1,2,2))
            if m is not None and test(m,H): return True
    return False
new=lambda m,H: m%24==2 and m<=2*H*H
gen=lambda m,H: m%8==2 and m<=2*H*H
for i in (40,52):
    st=[int(x) for x in json.load(open(f'stubborn_{i}.json'))]
    ob=[int(n) for n,_ in json.load(open(f'obst_{i}.json'))]
    print(i,'stubborn:',sum(rule_hits(n,i,new) for n in st),'/',len(st),' (m=2 mod 8 cap 2:',sum(rule_hits(n,i,gen) for n in st),')',
          ' old remaining failures:',sum(rule_hits(n,i,new) for n in ob),'/',len(ob),' (m=2 mod 8:',sum(rule_hits(n,i,gen) for n in ob),')')
