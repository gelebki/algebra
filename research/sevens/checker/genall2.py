"""Hierarchical certificate generation: chunks of width w, per_file chunks per file; each file proves its sub-band
bound by folding cntS_acc; the band file folds the file-level theorems."""
import sys, json
from gen import chunk, lean_chunk
from concurrent.futures import ProcessPoolExecutor
def f(x): return chunk(*x)
def fold(items, a_end, mk):
    # items: list of (q0,q1,X,termstring); returns term proving (sum X) * D^3 <= 2^20 cntS l q0first a_end
    term=None
    for (q0,q1,X,t) in reversed(items):
        term = f"({t})" if term is None else f"(cntS_acc l {q0} {q1} {a_end} {X} _ (by norm_num) (by norm_num) ({t})\n    {term})"
    return term
def nested(xs):
    s=str(xs[-1])
    for x in reversed(xs[:-1]): s=f"({x} + {s})"
    return s
def thm(name,qa,qb,items,doc):
    total=sum(x[2] for x in items)
    return f"""/-- {doc} -/
theorem {name} (l : ℕ) (hl : 14 ≤ l) : {total} * (2 ^ l) ^ 3 ≤ 2 ^ 20 * cntS l {qa} {qb} := by
  have h := {fold(items,qb,None)}
  have e : ({total} : ℕ) = {nested([x[2] for x in items])} := by norm_num
  rw [e]; exact h
""", total
if __name__=='__main__':
    w=int(sys.argv[1]); per_file=int(sys.argv[2]); tag=sys.argv[3]
    qs=[(q,min(q+w,1400)) for q in range(0,1400,w)]
    with ProcessPoolExecutor(4) as ex: res=list(ex.map(f,qs,chunksize=8))
    out='/home/user/algebra/lean/Proofs/Uniform/Cert/'
    files=[]; fitems=[]; info=[]
    for k in range(0,len(qs),per_file):
        name=f'{tag}_{k//per_file}'
        body='import Proofs.Uniform.MaskCheck\n\nnamespace Tetrahedral\nopen Simplex\n\n'
        items=[]
        for (q0,q1),(L,C) in zip(qs[k:k+per_file],res[k:k+per_file]):
            body+=lean_chunk(f'{tag}_c{q0}',q0,q1,L,C)+'\n'; items.append((q0,q1,(q1-q0)*C,f'{tag}_c{q0} l hl')); info.append((q0,q1,C))
        qa,qb=items[0][0],items[-1][1]
        t,tot=thm(f'{tag}_f{k//per_file}',qa,qb,items,f'Strips [{qa},{qb}).')
        body+=t
        open(out+name+'.lean','w').write(body+'\nend Tetrahedral\n'); files.append(name)
        fitems.append((qa,qb,tot,f'{tag}_f{k//per_file} l hl'))
    grand=sum(x[2] for x in fitems)
    imp="".join(f"import Proofs.Uniform.Cert.{f}\n" for f in files)
    t,_=thm(f'band_{tag}_cnt',0,1400,fitems,'All strips.')
    band=imp+f"""
namespace Tetrahedral
open Simplex

{t}
/-- Checked whole-band bound: {grand}/{1400*16*2**20} of every band [3200·D³, 25600·D³), D = 2^l, l ≥ 14. -/
theorem band_{tag} (l : ℕ) (hl : 14 ≤ l) :
    {grand} * (2 ^ l) ^ 3 ≤ 2 ^ 20 *
      ((Finset.Ico (3200 * (2 ^ l) ^ 3) (25600 * (2 ^ l) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  rw [← cntS_band]; exact band_{tag}_cnt l hl

end Tetrahedral
"""
    open(out+f'../{tag}Band.lean','w').write(band)
    json.dump({'w':w,'chunks':info,'files':files,'total':grand},open(f'{tag}.json','w'))
    from fractions import Fraction as F
    print('total',grand,'/',1400*16*2**20,'=',F(grand,1400*16*2**20),grand/(1400*16*2**20))
    print('weakest', sorted(info,key=lambda x:x[2])[:4])
