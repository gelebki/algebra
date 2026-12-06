import json, collections, sys, pilot
from pilot import tet, mval, nonexc, find_t
i=int(sys.argv[1]); rec=json.load(open(f'pilot_{i}_70291.json'))
fails=[int(x['n']) for x in rec if not x['hits'] and not x['watson']]
g=2**i; D=g//4
C=collections.Counter(); slots_per=collections.Counter(); ex=[]
for n in fails:
    t=find_t(n,D,i-2); sl=[]
    for j in range(64):
        k=2*(t+j*D); r=n-tet(k)
        if r<=0: break
        for dd in range(5):
            H=D<<dd; m=mval(r,H,(4,4,5))
            if m is None or m>64*H*H: continue
            if m%4==0: cls='0mod4 5m exc' if not nonexc(5*m) else 'BUG'
            elif m%4==2: cls='2mod4'
            else: cls=f'{m%4}mod4 m%5={m%5} m%9={m%9}'
            sl.append((j,dd,cls,m/(H*H)))
    slots_per[len(sl)]+=1
    first=sl[0][2] if sl else 'no 445 slot'
    C['%s'%(('odd' if 'mod4 m%' in first else first))]+=1
    ex.append((n,sl))
print('failures',len(fails),'445 slots per failure',dict(sorted(slots_per.items())))
print('first 445 slot class',dict(C))
allc=collections.Counter(s[2].split(' m%')[0] for _,sl in ex for s in sl)
print('all 445 slots by class',dict(allc))
json.dump([(str(n),sl) for n,sl in ex],open(f'obst_{i}.json','w'))
