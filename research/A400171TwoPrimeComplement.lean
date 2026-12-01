import research.A400171ComplementObstructions
import Mathlib

namespace A400171
open OMA.S_oeis_a400171

/-- Omitting another prime beyond a prefix obstruction cannot change that
prefix residue, so the obstruction persists. -/
theorem obstruction_survives_large_omitted_prime {p q k m r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (later : p < r) (le : p ≤ q)
    (miss : ¬p ∣ m) (prefixCongruence : primorialLog (primorial p) ≡ primorialLog m [MOD p])
    (prod : k*(m*r) = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) : False := by
  have nz : k*(m*r) ≠ 0 := by rw [prod]; exact primorial_ne_zero q
  have mn := left_ne_zero_of_mul (right_ne_zero_of_mul nz)
  have absent : ¬p ∣ m*r := by
    intro divides
    rcases hp.dvd_mul.mp divides with divides | divides
    · exact miss divides
    · have eq := (Nat.prime_dvd_prime_iff_eq hp hr).mp divides
      omega
  have residue : primorialLog (m*r) ≡ primorialLog m [MOD p] := by
    rw [log_mul mn hr.ne_zero]
    have lr : primorialLog r = primorial (r-1) := by simp [primorialLog, hr]
    rw [lr]
    have zero := Nat.modEq_zero_iff_dvd.mpr (hp.dvd_primorial_iff.mpr (by omega : p ≤ r-1))
    simpa using zero.add_left (primorialLog m)
  exact omitted_product_obstruction hp le absent (prefixCongruence.trans residue.symm) prod divides

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem omitted_two_prime_bound {q k r : ℕ} (hr : r.Prime)
    (prod : k*(2*r) = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) : r ≤ 523 := by
  by_contra large
  have rq : r ≤ q := hr.dvd_primorial_iff.mp (by rw [← prod]; exact dvd_mul_of_dvd_right (dvd_mul_left r 2) k)
  apply obstruction_survives_large_omitted_prime (p:=523) (m:=2) (by decide +kernel) hr
    (by omega) (by omega) (by decide +kernel) ?_ prod divides
  rw [log_primorial_sum]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem omitted_three_prime_bound {q k r : ℕ} (hr : r.Prime)
    (prod : k*(3*r) = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) : r ≤ 463 := by
  by_contra large
  have rq : r ≤ q := hr.dvd_primorial_iff.mp (by rw [← prod]; exact dvd_mul_of_dvd_right (dvd_mul_left r 3) k)
  apply obstruction_survives_large_omitted_prime (p:=463) (m:=3) (by decide +kernel) hr
    (by omega) (by omega) (by decide +kernel) ?_ prod divides
  rw [log_primorial_sum]
  decide +kernel


/-- With exactly two omitted prime factors, their product has an absolute bound;
no bound on q or k is assumed. -/
theorem two_prime_complement_bound {q k a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (prod : k*(a*b) = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) : a*b ≤ 1389 := by
  have md : a*b ∣ primorial q := by rw [← prod]; exact dvd_mul_left _ _
  have large : 3 ≤ q := by
    by_contra small
    have up : primorial q ≤ 2 := by
      have := primorial_mono (by omega : q ≤ 2)
      simpa using this
    have low : 4 ≤ a*b := Nat.mul_le_mul ha.two_le hb.two_le
    have := Nat.le_of_dvd (primorial_pos q) md
    omega
  rcases omitted_product_two_or_three large prod divides with two | three
  · rcases Nat.prime_two.dvd_mul.mp two with ad | bd
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ha).mp ad
      subst a
      have := omitted_two_prime_bound hb prod divides
      omega
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hb).mp bd
      subst b
      have := omitted_two_prime_bound ha (by simpa [Nat.mul_comm] using prod) divides
      omega
  · rcases Nat.prime_three.dvd_mul.mp three with ad | bd
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp ad
      subst a
      have := omitted_three_prime_bound hb prod divides
      omega
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hb).mp bd
      subst b
      have := omitted_three_prime_bound ha (by simpa [Nat.mul_comm] using prod) divides
      omega

end A400171
#print axioms A400171.obstruction_survives_large_omitted_prime
#print axioms A400171.omitted_two_prime_bound
#print axioms A400171.omitted_three_prime_bound

#print axioms A400171.two_prime_complement_bound
