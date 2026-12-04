"""Find a top-block bit with exactly one derivation (j4, j3, pair) in the exact Lean computation,
then the pair to delete for the failure test."""
import numpy as np
from gen import *
from gen import _s2pairs, _s3terms
B = 248019763; L = B - W + 1
ts = top_terms(L)
s3keys = sorted({k for (_, k1, _) in ts for k in (k1, k1 + 1)})
s2keys = sorted({k for k in s3keys for (_, k1, _) in _s3terms[k] for k in (k1, k1 + 1)})
top = (max(s2keys) + 2) * W
c2 = np.zeros(top, dtype=np.int64)
for k in s2keys:
    for (x, y) in _s2pairs[k]: c2[tv(x) + tv(y)] += 1
def c3_block(k):
    base = k * W; out = np.zeros(W, dtype=np.int64)
    for (j, k1, d) in _s3terms[k]:
        lo = base - tv(j); out += c2[lo:lo + W]
    return out
c3 = {k: c3_block(k) for k in s3keys}
c4 = np.zeros(W, dtype=np.int64)
for (j, k1, d) in ts:
    X = L - tv(j); arr = np.concatenate([c3[k1], c3[k1 + 1]])[d:d + W]; c4 += arr
assert (c4 > 0).all()
i = int(np.argmin(c4)); print("min derivations", c4[i], "at n =", L + i)
if c4[i] == 1:
    n = L + i
    for (j4, k1, d) in ts:
        m = n - tv(j4); k = m // W
        if k not in c3: continue
        for (j3, _, _) in _s3terms[k]:
            v = m - tv(j3)
            if v >= 0 and c2[v] > 0:
                for kk in s2keys:
                    for (x, y) in _s2pairs[kk]:
                        if tv(x) + tv(y) == v: print("unique path: j4", j4, "j3", j3, "pair", (x, y), "in S2 block", kk)
