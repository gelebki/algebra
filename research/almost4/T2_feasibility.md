# Option A / T2: does a critical-residue p-adic step help for Q? (feasibility, no-go)

## Setup

Take p ≡ ±1 (mod 12) and r with 3r² ≡ 1 (mod p²). Then

Q(r + pz) − Q(r) = p²·ψ(z),  ψ(z) = (p/6)z³ + (r/2)z² + (Q'(r)/p)z.

Restricting the small variables to y ≡ r (mod p) therefore costs a factor p in their number (Z = R/p) and buys divisibility p², i.e. "efficiency" e = 2. For cubes e = 3. For Q, e = 3 is impossible: Q'' = x vanishes only at 0, where Q' = −1/6 is a unit.

The large variables x are restricted to classes mod p on which Q is injective and Q' is a unit. Hensel then gives Q(x₁) ≡ Q(x₂) (mod p²) ⇒ x₁ ≡ x₂ (mod p²), so the shift is h ∈ p²ℤ.

## Bookkeeping in the real-diminishing-ranges framework (Vaughan 1985 / our Theorem A)

The binding constraint in Vaughan's method (R = P^{5/6}) is H := R³/P² ≤ P^{1/2}.

With efficiency e the shift range becomes H/p^e, so the constraint relaxes to R³ ≤ p^e·P^{5/2}. The diagonal, and hence the N₃ lower bound, is

N₃ ≫ P·Z² = P·R²/p² = P^{8/3}·p^{2e/3 − 2}.

- e = 3 (cubes): exactly break-even. This is consistent with genuine gains for cubes needing more than a single p-step (iteration and smooth-number recursion).
- e = 2 (Q at critical residues): a loss of p^{−2/3}.
- Our Theorem A framework (Cauchy–Schwarz version): the same computation gives N₃ ≤ P³/R^{1/2}, so there is no gain for any p.

## Conclusion

A single critical-residue p-adic step cannot improve exponents for Q. This matches Brady's remark that he "got stuck" on this idea.

What would be needed is a mechanism with effective efficiency > 3, or a recursion like the smooth-number method. The latter requires multiplicativity: x = uv ⇒ x³ = u³v³. For Q this fails, since Q(uv) − Q(uv') = u(v − v')(u²(v² + vv' + v'²) − 1)/6 has efficiency 1.

Side observation: if the small variables are confined to z ≤ 3r/p, then ψ is essentially quadratic, with Weyl exponent 1/2. This forces Z ≤ √(3R), which is too few variables, unless one averages over many primes p. That averaging variant is untested and speculative.
