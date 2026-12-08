import sys
from collections import defaultdict, Counter
E=defaultdict(list)
den=32768
for filename in sys.argv[1:]:
 for line in open(filename):
  f=line.split()
  if not f or f[0]!='C':continue
  x,y,l,u,D=map(int,f[1:])
  assert D==den and 0<=x<y<=2*den and den<=l<u<=8*den
  E[x].append((l,u,1)); E[y].append((l,u,-1))
E[0];E[2*den]
active=Counter(); opened={}; out=[]; prev=0
for position in sorted(E):
 if position>prev:
  last=den; un=[]
  for a,b in sorted(active):
   if a>last:un.append((last,a))
   last=max(last,b)
  if last<8*den:un.append((last,8*den))
  SU=set(un)
  for q in list(opened):
   if q not in SU:
    out.append((opened.pop(q),prev,*q))
  for q in SU:opened.setdefault(q,prev)
 for l,u,c in E[position]:
  active[l,u]+=c
  if active[l,u]==0:del active[l,u]
 prev=position
for q,x in opened.items():out.append((x,prev,*q))
out.sort(key=lambda z:-(z[1]-z[0])*(z[3]-z[2]))
assert all(x<y and l<u for x,y,l,u in out)
unc=sum((y-x)*(u-l) for x,y,l,u in out)
print(f"unclosed cells={len(out)} area={unc} coverage%={100*(1-unc/(14*den**2)):.12f}",file=sys.stderr)
for z in out:print(*z)
