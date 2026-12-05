"""For each p-bin and each class r = n mod 4 (= t mod 4, since D = 0 mod 4 and Q(2t) = t mod 4), the minimum over the
16 theta-bins of the covered fraction of residue pairs with t = r (mod 4).  A p-bin with minimum 1 would be a
candidate uniform interval for that class (same exact counting as density2)."""
import sys
sys.argv=[sys.argv[0],'EXT144']
src=open('density2.py').read().split('num=0; boxes=0')[0]
exec(src)
best={1:[],3:[],0:[],2:[]}
p=F(50)
while p<400:
    mins={r:1.0 for r in range(4)}
    th=F(0)
    while th<1:
        mask=cover_mask(active(p,p+F(1,PB),th,th+F(1,TB)))
        for r in range(4):
            mins[r]=min(mins[r],float(mask[r::4].mean()))
        th+=F(1,TB)
    for r in range(4): best[r].append((mins[r],float(p)))
    p+=F(1,PB)
for r in (1,3,0,2):
    b=sorted(best[r],reverse=True)[:5]
    full=[x[1] for x in best[r] if x[0]==1.0]
    print(f'n = {r} (mod 4): p-bins fully covered for every theta: {len(full)} {full[:8]}; best minima {[(round(a,4),c) for a,c in b]}',flush=True)
