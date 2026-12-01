import research.A400171ComplementObstructions
import Mathlib

namespace A400171
open OMA.S_oeis_a400171 Finset

/-- A prefix obstruction remains valid after adjoining any omitted product
whose prime factors all lie beyond the obstruction prime. -/
theorem obstruction_survives_high_tail {p q k m r : ℕ}
    (hp : p.Prime) (le : p ≤ q) (miss : ¬p ∣ m)
    (residue : primorialLog (primorial p) ≡ primorialLog m [MOD p])
    (high : ∀ s ∈ r.primeFactors, p < s)
    (prod : k*(m*r) = primorial q)
    (divides : primorialLog k ∣ arithmeticDerivative k) : False := by
  have nz : k*(m*r) ≠ 0 := by rw [prod]; exact primorial_ne_zero q
  have mn := left_ne_zero_of_mul (right_ne_zero_of_mul nz)
  have rn := right_ne_zero_of_mul (right_ne_zero_of_mul nz)
  have absent : ¬p ∣ r := by
    intro pd
    have := high p (Nat.mem_primeFactors.mpr ⟨hp,pd,rn⟩)
    omega
  have filter : r.primeFactors.filter (· ≤ p) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro s hs small
    have := high s hs
    omega
  have zero : primorialLog r ≡ 0 [MOD p] := by
    simpa only [filter, Finset.sum_empty] using log_prefix_residue r hp
  have same : primorialLog (m*r) ≡ primorialLog m [MOD p] := by
    rw [log_mul mn rn]
    simpa using zero.add_left (primorialLog m)
  exact omitted_product_obstruction hp le
    (fun h => (hp.dvd_mul.mp h).elim miss absent)
    (residue.trans same.symm) prod divides

/-- Every valid extension of an obstructed omitted prefix must omit another
prime no larger than its obstruction witness. -/
theorem omitted_tail_has_small_prime {p q k m r : ℕ}
    (hp : p.Prime) (le : p ≤ q) (miss : ¬p ∣ m)
    (residue : primorialLog (primorial p) ≡ primorialLog m [MOD p])
    (prod : k*(m*r) = primorial q)
    (divides : primorialLog k ∣ arithmeticDerivative k) :
    ∃ s ∈ r.primeFactors, s ≤ p := by
  by_contra none
  push_neg at none
  exact obstruction_survives_high_tail hp le miss residue none prod divides

end A400171
#print axioms A400171.obstruction_survives_high_tail
#print axioms A400171.omitted_tail_has_small_prime
