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
    out.append(f"def T2_{tag} : List (ℕ × ℕ) := [" + ", ".join(f"({k}, L2_{tag}_{k})" for k in s2keys) + "]\n\n")
    out.append(f"theorem T2_{tag}_cert : ∀ p ∈ T2_{tag}, Cert 2 (p.1 * BW) p.2 := by\n  unfold T2_{tag}\n  exact "
               + forall_chain("c2_" + tag + "_{}", s2keys) + "\n\nend Tetrahedral\n")
    open(f"{outdir}/P2_{tag}.lean", "w").write("".join(out))
    # level 3
    out = [HDR.replace("import Proofs.BlockCert", f"import Proofs.Cert4.P2_{tag}")]
    for k in s3keys:
        out.append(f"def L3_{tag}_{k} : ℕ := {lit(_s3[k])}\n")
        out.append(f"theorem c3_{tag}_{k} : Cert 3 ({k} * BW) L3_{tag}_{k} := by\n"
                   f"  have h : L3_{tag}_{k} = liftMask (tab T2_{tag}) (autoTerms ({k} * BW) allJ) := by decide +kernel\n"
                   f"  rw [h]; exact cert_lift 2 _ (cert_tab 2 _ T2_{tag}_cert) _ _ (liftOK_auto _ _)\n\n")
    out.append(f"def T3_{tag} : List (ℕ × ℕ) := [" + ", ".join(f"({k}, L3_{tag}_{k})" for k in s3keys) + "]\n\n")
    out.append(f"theorem T3_{tag}_cert : ∀ p ∈ T3_{tag}, Cert 3 (p.1 * BW) p.2 := by\n  unfold T3_{tag}\n  exact "
               + forall_chain("c3_" + tag + "_{}", s3keys) + "\n\nend Tetrahedral\n")
    open(f"{outdir}/P3_{tag}.lean", "w").write("".join(out))
    # top blocks
    out = [HDR.replace("import Proofs.BlockCert", f"import Proofs.Cert4.P3_{tag}")]
    for L, ts in tops.items():
        js = [j for (j, _, _) in ts]
        out.append(f"theorem four_{tag}_{L} (n : ℕ) (h1 : {L} ≤ n) (h2 : n ≤ {L + W - 1}) : SumOfAtMost 3 4 n := by\n"
                   f"  have hc := cert_lift 3 (tab T3_{tag}) (cert_tab 3 _ T3_{tag}_cert) {L} _ (liftOK_auto {L} {js})\n"
                   f"  have hf : liftMask (tab T3_{tag}) (autoTerms {L} {js}) &&& (2 ^ BW - 1) = 2 ^ BW - 1 := by decide +kernel\n"
                   f"  exact cover_of_full hc hf n h1 (by have : BW = 65536 := rfl; omega)\n\n")
    out.append("end Tetrahedral\n")
    open(f"{outdir}/Top_{tag}.lean", "w").write("".join(out))
    return s2keys, s3keys, tops
if __name__ == "__main__":
    B = 248019763
    L = B - W + 1
    s2k, s3k, tops = emit("pilot", [L], "/home/user/algebra/lean/Proofs/Cert4")
    print("emitted", len(s2k), "S2,", len(s3k), "S3, top terms", len(tops[L]))
