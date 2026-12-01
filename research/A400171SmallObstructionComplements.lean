import research.A400171PrimeComplement
import Mathlib

namespace A400171
open OMA.S_oeis_a400171 Finset

/-- Omitted products paired with a fixed prime obstruction. -/
def smallObstructionPairs : Finset (ℕ × ℕ) :=
  {(6,19), (10,11), (22,233), (38,263), (58,283), (62,59),
   (82,83), (86,47), (106,59), (202,191), (218,271), (21,103),
   (33,19), (39,17), (57,73), (69,179), (93,109), (111,499),
   (159,499), (177,101), (447,233), (453,293), (573,379),
   (1059,509), (1191,479)}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem small_obstruction_certificate :
    ∀ mp ∈ smallObstructionPairs, mp.2.Prime ∧ mp.2 ≤ 523 ∧ ¬mp.2 ∣ mp.1 ∧
      (∑ p ∈ mp.2.primesLE, primorial (p-1)) ≡ primorialLog mp.1 [MOD mp.2] := by
  decide +kernel

theorem small_obstruction_complement_bound {q k m : ℕ}
    (shape : m ∈ smallObstructionPairs.image Prod.fst)
    (prod : k*m = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) :
    q < 523 := by
  obtain ⟨⟨m',p⟩, member, eq⟩ := Finset.mem_image.mp shape
  change m' = m at eq
  subst m'
  obtain ⟨hp, bound, absent, residue⟩ := small_obstruction_certificate (m,p) member
  by_contra large
  exact omitted_product_obstruction hp (by omega) absent
    (by simpa only [log_primorial_sum] using residue) prod divides

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem small_obstruction_quotient_certificate :
    ∀ q ∈ (522 : ℕ).primesLE, ∀ mp ∈ smallObstructionPairs,
      mp.1 ∣ primorial q →
      mp.1 * ((∑ p ∈ q.primesLE, primorial (p-1)) - primorialLog mp.1) ∣
        ((∑ p ∈ q.primesLE, primorial q / p) -
          (primorial q / mp.1) * arithmeticDerivative mp.1) →
      primorial q / mp.1 ∈ ({1,10,5005} : Finset ℕ) := by
  decide +kernel

/-- These 25 omitted products are completely classified, without an initial
bound on the primorial parameter or on k. -/
theorem classify_small_obstruction_complement {q k m : ℕ} (hq : q.Prime) (hk : 1 < k)
    (shape : m ∈ smallObstructionPairs.image Prod.fst)
    (prod : k*m = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) :
    k ∈ ({10,5005} : Finset ℕ) := by
  have bound := small_obstruction_complement_bound shape prod divides
  have kn : k ≠ 0 := by omega
  have mn : m ≠ 0 := right_ne_zero_of_mul (by rw [prod]; exact primorial_ne_zero q)
  have kEq : primorial q / m = k := Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero mn) prod.symm
  have logs := log_mul kn mn
  have ders := derivative_mul kn mn
  rw [prod] at logs ders
  have test : m * (primorialLog (primorial q) - primorialLog m) ∣
      arithmeticDerivative (primorial q) - (primorial q / m) * arithmeticDerivative m := by
    rw [logs, ders, kEq, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact mul_dvd_mul_left m divides
  rw [log_primorial_sum, derivative_primorial_sum] at test
  obtain ⟨⟨m',p⟩, member, eq⟩ := Finset.mem_image.mp shape
  change m' = m at eq
  subst m'
  have mem := small_obstruction_quotient_certificate q
    (Nat.mem_primesLE.mpr ⟨by omega,hq⟩) (m,p) member
    (by rw [← prod]; exact dvd_mul_left m k) test
  rw [kEq] at mem
  simpa [show k ≠ 1 by omega] using mem

/-- The missing-prime multiplier exclusion holds for each of these 25
omitted products, without requiring the reduction's extra quotient bound. -/
theorem small_obstruction_omission_excludes_multiplier {q m u : ℕ} (hq : q.Prime)
    (shape : m ∈ smallObstructionPairs.image Prod.fst)
    (md : m ∣ primorial q) (miss : ¬q ∣ m) (hu : 2 ≤ u) :
    arithmeticDerivative (primorial q) ≠
      (primorial q / m) * arithmeticDerivative m +
      m * (u * (primorialLog (primorial q) - primorialLog m)) := by
  intro identity
  let k := primorial q / m
  have prod : k*m = primorial q := Nat.div_mul_cancel md
  have nz : k*m ≠ 0 := by rw [prod]; exact primorial_ne_zero q
  have kn := left_ne_zero_of_mul nz
  have mn := right_ne_zero_of_mul nz
  have qk : q ∣ k :=
    (hq.dvd_mul.mp (prod ▸ hq.dvd_primorial_iff.mpr le_rfl)).resolve_right miss
  have hk : 1 < k := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero kn) qk)
  have logs := log_mul kn mn
  have ders := derivative_mul kn mn
  rw [prod] at logs ders
  change arithmeticDerivative (primorial q) = k * arithmeticDerivative m +
    m * (u * (primorialLog (primorial q) - primorialLog m)) at identity
  rw [logs, Nat.add_sub_cancel, ders] at identity
  have cancel : m * arithmeticDerivative k = m * (u * primorialLog k) := by omega
  have eq : arithmeticDerivative k = u * primorialLog k :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero mn) cancel
  have div : primorialLog k ∣ arithmeticDerivative k := by rw [eq]; exact dvd_mul_left _ _
  have mem := classify_small_obstruction_complement hq hk shape prod div
  have values : arithmeticDerivative k = primorialLog k ∧ 0 < primorialLog k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h|h <;> rw [h] <;> decide +kernel
  rw [values.1] at eq
  have one : u = 1 := Nat.eq_of_mul_eq_mul_right values.2 (by simpa using eq.symm)
  omega

end A400171
#print axioms A400171.small_obstruction_complement_bound
#print axioms A400171.classify_small_obstruction_complement
#print axioms A400171.small_obstruction_omission_excludes_multiplier
