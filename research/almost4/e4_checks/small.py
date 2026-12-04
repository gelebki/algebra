from checks import counts, sing
import math
worst = []
for p in [q for q in range(5, 200) if all(q % d for d in range(2, int(q**0.5)+1))]:
    N = counts(p)
    m = min((N[(6*n) % p] - sing(p, 6*n)) / p**3 for n in range(p))
    worst.append((p, m))
print([(p, round(m, 3)) for p, m in worst[:12]])
print("min over p<200:", min(m for _, m in worst), "; product over 5<=p<200 of min:", math.prod(m for _, m in worst))
