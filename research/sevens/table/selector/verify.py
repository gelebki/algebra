"""Deterministic verifier for REPORT25.  `python3 verify.py` (~3 min); `--full` adds the 4000-target transition
audit at k = 50 and re-verifies every complete miss for k = 50..300 from scratch.  Every check asserts."""
import subprocess, sys, os, random
FULL='--full' in sys.argv
here=os.path.dirname(os.path.abspath(__file__)); os.chdir(here)
def run(cmd,cwd=None): return subprocess.run(cmd,shell=True,capture_output=True,text=True,cwd=cwd,check=True).stdout
def ok(c,msg):
    if not c: raise AssertionError(msg)
    print("  ok  ",msg)
from selector import *
from transition import check
from regress import n60,n96
print("1. regressions (one-row selector)")
k,lv,first=select(n60)
ok(k==60 and first[0]==4 and first[1][0]==7 and first[1][3]==2154810345290319724,"k=60 REPORT24 target passes at (a,i)=(4,7), r=2154810345290319724")
ok(all(x[2]=='no root in window' for a in range(4) for x in lv[a]),"k=60: every shot at a<=3 is 'no root in window'")
k,lv,first=select(n96)
ok(k==96 and first[0]==23 and first[1][0]==37 and first[1][3]==141483853963047083248573073260
   and first[1][4]==729383203293076820911785629121677258843625908502607312402,"k=96: first pass at (a,i)=(23,37) with the stated r and M")
forb=[(a,i,s,M%8) for a in range(23) for (i,s,st,r,M) in lv[a] if st!='no root in window']
ok(forb==[(8,13,0,7),(20,32,-1,4),(22,35,0,7)],"k=96: a<=22 all miss; roots in window only at a=8,20,22 (M forbidden)")
print("2. REPORT23 closure and REPORT24 regressions")
o=run("python3 cover3.py 8 4 6",cwd="../oddlift"); ok("ALL CERTIFIED" in o,"REPORT23 first residual class: all 16 root classes certified")
o=run("python3 cover_all.py 8 4 6",cwd="../oddlift"); ok("classes certified 480/480" in o,"REPORT23: 480/480 residual classes certified")
o=run("python3 verify.py",cwd="../tail"); ok("ALL CHECKS PASSED" in o,"REPORT24 fast verifier passes")
o=run("python3 tower.py 4 12",cwd="../tower"); ok("HOLE 8/27" in o and "undecided 0" in o,"REPORT24 tower a<=4: 216/729 = 8/27 reproduced (corrected (3,4,4)/extension handling)")
print("3. exact transition laws T1-T5")
ok(check(n60)=={} and check(n96)=={},"T1-T5 hold on both regressions")
random.seed(7); kk=50; h=1<<kk; bad={}
NB=4000 if FULL else 300
for t in range(NB):
    n=random.randrange(h**3,8*h**3)
    if t%2==0: n-=n%4
    for x,v in check(n).items(): bad[x]=bad.get(x,0)+v
ok(bad=={},f"T1-T5 hold on {NB} k=50 band targets (half with 4|n)")
print("4. complete misses (entire allowed range)")
ks=[]
for f in sorted(x for x in os.listdir('.') if x.startswith('allk_misses_')):
    for line in open(f):
        k_,n_=map(int,line.split()); ks.append((k_,n_))
kset=sorted(k_ for k_,_ in ks)
ok(kset==list(range(50,301)),"a complete-miss target is recorded for every k = 50..300")
todo=ks if FULL else [x for x in ks if x[0] in (50,51,60,96,150,200,300)]
for (k_,n_) in todo:
    kk2,lv2,first2=select(n_)
    ok(kk2==k_ and first2 is None and max(lv2)>=0, f"k={k_}: n has NO passing shot at any a=0..{max(lv2)}, any u, any branch")
END=4962545917459763548345479408217967022324565755
ok(all(n_>END for k_,n_ in ks if k_>=51),"every recorded miss with k>=51 exceeds the published endpoint 4962545917459763548345479408217967022324565755")
print("ALL CHECKS PASSED")
