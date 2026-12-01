import research.A400171ComplementObstructions
import Mathlib

namespace A400171
open OMA.S_oeis_a400171 Finset

theorem derivative_primorial_sum (q : ℕ) :
    arithmeticDerivative (primorial q) = ∑ p ∈ q.primesLE, primorial q / p := by
  unfold arithmeticDerivative
  rw [primeFactors_primorial]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hp
  rw [Nat.factorization_eq_one_of_squarefree (squarefree_primorial q) prime
    (prime.dvd_primorial_iff.mpr le), one_mul]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem small_complement_certificate :
    ∀ q ∈ (522 : ℕ).primesLE, ∀ m ∈ ({2,3} : Finset ℕ), m ∣ primorial q →
      m * ((∑ p ∈ q.primesLE, primorial (p-1)) - primorialLog m) ∣
        ((∑ p ∈ q.primesLE, primorial q / p) - primorial q / m) →
      primorial q / m ∈ ({1,2,10,15} : Finset ℕ) := by
  decide +kernel

/-- A complete unbounded classification when the omitted product has at most
one distinct prime factor. The only eligible k are 2, 10, and 15. -/
theorem classify_prime_power_complement {q k m : ℕ} (hq : q.Prime) (hk : 1 < k)
    (shape : m = 1 ∨ IsPrimePow m) (prod : k*m = primorial q)
    (divides : primorialLog k ∣ arithmeticDerivative k) : k ∈ ({2,10,15} : Finset ℕ) := by
  have bound := prime_power_complement_bound shape prod divides
  have kn : k ≠ 0 := by omega
  have mn : m ≠ 0 := right_ne_zero_of_mul (by rw [prod]; exact primorial_ne_zero q)
  by_cases small : q < 3
  · have eq : q = 2 := by have := hq.two_le; omega
    subst q
    have kd : k ∣ 2 := by
      have : k ∣ primorial 2 := by rw [← prod]; exact dvd_mul_right k m
      simpa using this
    rcases (Nat.dvd_prime Nat.prime_two).mp kd with one | two
    · omega
    · simp [two]
  have omits := omitted_product_two_or_three (by omega : 3 ≤ q) prod divides
  have sf : Squarefree m := by
    intro x hx
    exact squarefree_primorial q x (hx.trans (by rw [← prod]; exact dvd_mul_left m k))
  have mm : m ∈ ({2,3} : Finset ℕ) := by
    rcases shape with one | power
    · subst m
      exact False.elim (omits.elim Nat.prime_two.not_dvd_one Nat.prime_three.not_dvd_one)
    · have prime := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨sf, power⟩
      rcases omits with two | three
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp two
        simp [← this]
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp three
        simp [← this]
  have dm : arithmeticDerivative m = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at mm
    rcases mm with rfl | rfl <;> decide +kernel
  have kEq : primorial q / m = k := Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero mn) prod.symm
  have logs := log_mul kn mn
  have ders := derivative_mul kn mn
  rw [prod] at logs ders
  rw [dm, mul_one] at ders
  have test : m * (primorialLog (primorial q) - primorialLog m) ∣
      arithmeticDerivative (primorial q) - primorial q / m := by
    rw [logs, ders, kEq, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact mul_dvd_mul_left m divides
  rw [log_primorial_sum, derivative_primorial_sum] at test
  have mem := small_complement_certificate q (Nat.mem_primesLE.mpr ⟨by omega, hq⟩) m mm
    (by rw [← prod]; exact dvd_mul_left m k) test
  rw [kEq] at mem
  simpa [show k ≠ 1 by omega] using mem


/-- The missing-prime reduction's H1 holds when the omitted product is one or
a prime power; in this region its additional quotient bound is unnecessary. -/
theorem prime_power_omission_excludes_multiplier {q m u : ℕ} (hq : q.Prime)
    (shape : m = 1 ∨ IsPrimePow m) (md : m ∣ primorial q) (miss : ¬q ∣ m) (hu : 2 ≤ u) :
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
  have eq : arithmeticDerivative k = u * primorialLog k := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero mn) cancel
  have div : primorialLog k ∣ arithmeticDerivative k := by rw [eq]; exact dvd_mul_left _ _
  have mem := classify_prime_power_complement hq hk shape prod div
  have values : arithmeticDerivative k = primorialLog k ∧ 0 < primorialLog k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h|h|h <;> rw [h] <;> decide +kernel
  rw [values.1] at eq
  have one : u = 1 := Nat.eq_of_mul_eq_mul_right values.2 (by simpa using eq.symm)
  omega

end A400171
#print axioms A400171.classify_prime_power_complement

#print axioms A400171.prime_power_omission_excludes_multiplier
