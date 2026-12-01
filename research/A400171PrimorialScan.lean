import research.A400171ComplementObstructions
import Mathlib

namespace A400171
open OMA.S_oeis_a400171 Finset

theorem primorial_next (n : ℕ) :
    primorial (n+1) = if (n+1).Prime then primorial n * (n+1) else primorial n := by
  rw [primorial_eq_prod_primesLE, Nat.primesLE_succ, primorial_eq_prod_primesLE]
  by_cases hp : (n+1).Prime
  · have absent : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
    simp [hp, absent, Nat.mul_comm]
  · simp [hp]

theorem log_primorial_next {n : ℕ} (hp : (n+1).Prime) :
    primorialLog (primorial (n+1)) = primorialLog (primorial n) + primorial n := by
  rw [primorial_next, if_pos hp, log_mul (primorial_ne_zero n) hp.ne_zero]
  simp [primorialLog, hp]

theorem derivative_primorial_next {n : ℕ} (hp : (n+1).Prime) :
    arithmeticDerivative (primorial (n+1)) =
      arithmeticDerivative (primorial n) * (n+1) + primorial n := by
  rw [primorial_next, if_pos hp, derivative_mul (primorial_ne_zero n) hp.ne_zero]
  simp [arithmeticDerivative, hp, Nat.mul_comm]

/-- Check each prime once, carrying exact product, logarithm and derivative. -/
def scanPrimorial (test : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | fuel+1, n, product, log, derivative =>
    if (n+1).Prime then
      test (n+1) (product*(n+1)) (log+product) (derivative*(n+1)+product) &&
        scanPrimorial test fuel (n+1) (product*(n+1)) (log+product) (derivative*(n+1)+product)
    else scanPrimorial test fuel (n+1) product log derivative

theorem scanPrimorial_sound (test : ℕ → ℕ → ℕ → ℕ → Bool) (fuel : ℕ) :
    ∀ n, scanPrimorial test fuel n (primorial n)
      (primorialLog (primorial n)) (arithmeticDerivative (primorial n)) = true →
    ∀ q, q.Prime → n < q → q ≤ n+fuel →
      test q (primorial q) (primorialLog (primorial q))
        (arithmeticDerivative (primorial q)) = true := by
  induction fuel with
  | zero => intro n checked q hq low high; omega
  | succ fuel ih =>
    intro n checked q hq low high
    by_cases hp : (n+1).Prime
    · have product : primorial n * (n+1) = primorial (n+1) := by
        rw [primorial_next, if_pos hp]
      have logs := log_primorial_next hp
      have ders := derivative_primorial_next hp
      rw [scanPrimorial, if_pos hp, product, ← logs, ← ders, Bool.and_eq_true] at checked
      by_cases eq : q = n+1
      · subst q
        exact checked.1
      · exact ih (n+1) checked.2 q hq (by omega) (by omega)
    · have same : primorial (n+1) = primorial n := by rw [primorial_next, if_neg hp]
      rw [scanPrimorial, if_neg hp, ← same] at checked
      exact ih (n+1) checked q hq (by
        have ne : q ≠ n+1 := fun eq => hp (eq ▸ hq)
        omega) (by omega)

end A400171
#print axioms A400171.scanPrimorial_sound
