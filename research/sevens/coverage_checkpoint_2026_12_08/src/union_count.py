import sys
from collections import defaultdict, Counter
E=defaultdict(list)
for filename in sys.argv[1:]:
 for line in open(filename):
  fields=line.split()
  if not fields or fields[0]!='C':continue
  x,y,l,u,D=map(int,fields[1:])
  assert D==32768
  E[x].append((l,u,1)); E[y].append((l,u,-1))
active=Counter(); last=0; area=0
for position in sorted(E):
 if active and position!=last:
  edge=0; length=0
  for x,y in sorted(active):
   if y>edge:length+=y-max(x,edge)
   edge=max(edge,y)
  area+=(position-last)*length
 for l,u,change in E[position]:
  active[l,u]+=change
  if active[l,u]==0:del active[l,u]
 last=position
print(area,14*32768**2,100*area/(14*32768**2))
print(area*(1<<59),7*(1<<90))
