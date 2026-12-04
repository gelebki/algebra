"""Emit Lean certificate files for a set of top blocks (untrusted; Lean re-checks everything)."""
import sys, os
sys.set_int_max_str_digits(0)
from gen import *
from gen import _s2pairs, _s3terms, _s3
def pack(ps):
    c = 0
    for i, (x, y) in enumerate(ps):
        assert x < 1024 and y < 1024
        c |= (x * 1024 + y) << (20 * i)
    return c
def lit(m): return "0x" + format(m, "x") if m else "0"
HDR = "import Proofs.BlockCert\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace Tetrahedral\n\nopen Simplex\n\n"
def forall_chain(name_fmt, keys):
    s = "List.forall_mem_nil _"
    for k in reversed(keys):
        s = f"List.forall_mem_cons.2 ⟨{name_fmt.format(k)}, {s}⟩"
    return s
def tree(keys, lname, cname, s):
    """Lean term for a BT over indices [0, 2^d) and its BT.Good proof term (rooted at c=0, st=1)."""
    keyset = set(keys); d = 0
    while (1 << d) <= max(keys): d += 1
    def build(c, st, depth):
        if depth == 0:
            if c in keyset: return (f"(.leaf {lname.format(c)})", f"(BT.good_leaf (c := {c}) (st := {st}) {cname.format(c)})")
            return ("(.leaf 0)", f"(BT.good_leaf (c := {c}) (st := {st}) (cert_zero {s} _))")
        t1, p1 = build(c, 2 * st, depth - 1); t2, p2 = build(c + st, 2 * st, depth - 1)
        return (f"(.node {t1} {t2})", f"(BT.good_node (c := {c}) (st := {st}) {p1} {p2})")
    return build(0, 1, d)
def emit(tag, Ls, outdir, drop=None):
    """drop = (k, pair) removes one witness pair from S2 block k (failure test)."""
    tops = {L: top_terms(L) for L in Ls}
    s3keys = sorted({k for ts in tops.values() for (_, k1, _) in ts for k in (k1, k1 + 1)})
    s2keys = sorted({k for k in s3keys for (_, k1, _) in _s3terms[k] for k in (k1, k1 + 1)})
    os.makedirs(outdir, exist_ok=True)
    # level 2
    out = [HDR.replace("import Proofs.BlockCert", "import Proofs.BlockCert")]
    for k in s2keys:
        ps = list(_s2pairs[k])
        if drop and drop[0] == k: ps.remove(drop[1])
        m = 0
        for (x, y) in ps:
            v = tv(x) + tv(y) - k * W
            m |= 1 << v
        out.append(f"def L2_{tag}_{k} : ℕ := {lit(m)}\n")
        out.append(f"theorem c2_{tag}_{k} : Cert 2 ({k} * BW) L2_{tag}_{k} := by\n"
                   f"  have h : L2_{tag}_{k} = pairMask ({k} * BW) (unpack {pack(ps)} {len(ps)}) := by decide +kernel\n"
                   f"  rw [h]; exact cert_pairMask _ _\n\n")
    t, pf = tree(s2keys, "L2_" + tag + "_{}", "c2_" + tag + "_{}", 2)
    out.append(f"def T2_{tag} : BT := {t}\n\n")
    out.append(f"theorem T2_{tag}_good : BT.Good 2 T2_{tag} 0 1 := {pf}\n\nend Tetrahedral\n")
    open(f"{outdir}/P2_{tag}.lean", "w").write("".join(out))
    # level 3, in chunk files of CH3 blocks
    CH3 = int(os.environ.get("CH3", "8"))
    chunks = [s3keys[i:i+CH3] for i in range(0, len(s3keys), CH3)]
    for ci, ck in enumerate(chunks):
        out = [HDR.replace("import Proofs.BlockCert", f"import Proofs.Cert4.P2_{tag}")]
        for k in ck:
            out.append(f"def L3_{tag}_{k} : ℕ := {lit(_s3[k])}\n")
            out.append(f"theorem c3_{tag}_{k} : Cert 3 ({k} * BW) L3_{tag}_{k} := by\n"
                       f"  have h : L3_{tag}_{k} = liftMask T2_{tag}.get (autoTerms ({k} * BW) allJ) := by decide +kernel\n"
                       f"  rw [h]; exact cert_lift 2 _ (BT.cert_get T2_{tag}_good) _ _ (liftOK_auto _ _)\n\n")
        out.append("end Tetrahedral\n")
        open(f"{outdir}/P3_{tag}_c{ci}.lean", "w").write("".join(out))
    out = ["".join(f"import Proofs.Cert4.P3_{tag}_c{ci}\n" for ci in range(len(chunks)))
           + HDR.replace("import Proofs.BlockCert\n", "")]
    t, pf = tree(s3keys, "L3_" + tag + "_{}", "c3_" + tag + "_{}", 3)
    out.append(f"def T3_{tag} : BT := {t}\n\n")
    out.append(f"theorem T3_{tag}_good : BT.Good 3 T3_{tag} 0 1 := {pf}\n\nend Tetrahedral\n")
    open(f"{outdir}/P3_{tag}.lean", "w").write("".join(out))
    globals()["NCHUNK3"] = len(chunks)
    # top blocks
    out = [HDR.replace("import Proofs.BlockCert", f"import Proofs.Cert4.P3_{tag}")]
    for L, ts in tops.items():
        js = [j for (j, _, _) in ts]
        out.append(f"theorem four_{tag}_{L} (n : ℕ) (h1 : {L} ≤ n) (h2 : n ≤ {L + W - 1}) : SumOfAtMost 3 4 n := by\n"
                   f"  have hc := cert_lift 3 T3_{tag}.get (BT.cert_get T3_{tag}_good) {L} _ (liftOK_auto {L} {js})\n"
                   f"  have hf : liftMask T3_{tag}.get (autoTerms {L} {js}) &&& (2 ^ BW - 1) = 2 ^ BW - 1 := by decide +kernel\n"
                   f"  exact cover_of_full hc hf n h1 (by have : BW = 65536 := rfl; omega)\n\n")
    out.append("end Tetrahedral\n")
    open(f"{outdir}/Top_{tag}.lean", "w").write("".join(out))
    return s2keys, s3keys, tops
if __name__ == "__main__":
    B = 248019763
    L = B - W + 1
    s2k, s3k, tops = emit("pilot", [L], "/home/user/algebra/lean/Proofs/Cert4")
    print("emitted", len(s2k), "S2,", len(s3k), "S3, top terms", len(tops[L]))
