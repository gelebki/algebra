import sys
sys.set_int_max_str_digits(0)
from gen import *
from gen import _s2pairs
from emit import pack, lit
B = 248019763; L = B - W + 1
ts = top_terms(L)
k = 300; s2(k)
ps = _s2pairs[k]
vals = {}
for p in ps: vals.setdefault(tv(p[0]) + tv(p[1]), []).append(p)
v, (p,) = next((v, q) for v, q in vals.items() if len(q) == 1)   # isolated bit: exactly one pair
full = s2(k); ps2 = [q for q in ps if q != p]
print("isolated S2 bit at", v, "pair", p)
js = [j for (j, _, _) in ts]
out = ["import Proofs.Cert4.P3_pilot\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace Tetrahedral\n\n"]
out.append(f"def Lfull : ℕ := {lit(full)}\n")
out.append(f"-- (a) literal claims bit {v - k*W}; its sole witness pair {p} is deleted from the code\n")
out.append(f"theorem fail_a : Lfull = pairMask ({k} * BW) (unpack {pack(ps2)} {len(ps2)}) := by decide +kernel\n\n")
out.append(f"-- (b) top block with its last shift removed: coverage is incomplete\n")
out.append(f"theorem fail_b : liftMask T3_pilot.get (autoTerms {L} {js[:-1]}) &&& (2 ^ BW - 1) = 2 ^ BW - 1 := by decide +kernel\n\nend Tetrahedral\n")
open("/home/user/algebra/lean/Proofs/Cert4/FailTest.lean", "w").write("".join(out))
# sanity: is (b) really incomplete in the simulation?
from gen import win, s3
m = 0
for (j, k1, d) in ts[:-1]: m |= win(s3(k1), s3(k1+1), d)
print("(b) simulated full:", m == FULL)
