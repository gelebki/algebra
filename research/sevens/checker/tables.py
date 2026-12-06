from export import CLS
def Pc(rid,dd,c): return c%(2**dd)==0 and CLS[rid][(c//2**dd)%64]
out=[]
for rid in range(9):
    for dd in range(5):
        v=sum(1<<c for c in range(1024) if Pc(rid,dd,c))
        out.append(f"  | {rid}, {dd} => {v}")
print("def RmTab : ℕ → ℕ → ℕ\n"+"\n".join(out)+"\n  | _, _ => 0")
import numpy as np
a=np.arange(1024); r=(a*a)%256
rows=[(int(x),int((r==x).sum())) for x in sorted(set(r))]
print("def rowL : List (ℕ × ℕ) := "+str(rows).replace("(","(").replace(" ",""))
