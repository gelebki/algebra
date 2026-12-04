"""Topological order of Proofs modules (excluding Cert4) needed by a target module."""
import re, sys, os
root = "/home/user/algebra/lean"
def imports(mod):
    f = os.path.join(root, mod.replace(".", "/") + ".lean")
    return [m for m in re.findall(r"^import (Proofs[\w.]*)", open(f).read(), re.M)]
order, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for d in imports(m):
        visit(d)
    order.append(m)
for t in sys.argv[1:]: visit(t)
print("\n".join(m for m in order if not m.startswith("Proofs.Cert4")))
