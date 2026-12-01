import research.A400171PrimorialScan
import Mathlib

namespace A400171
open OMA.S_oeis_a400171

/-- Advance a checkpoint state without retaining tests of earlier prefixes. -/
def advancePrimorial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, product, log, derivative => (product,log,derivative)
  | fuel+1, n, product, log, derivative =>
    if (n+1).Prime then
      advancePrimorial fuel (n+1) (product*(n+1)) (log+product) (derivative*(n+1)+product)
    else advancePrimorial fuel (n+1) product log derivative

theorem advancePrimorial_correct (fuel n : ℕ) :
    advancePrimorial fuel n (primorial n) (primorialLog (primorial n))
      (arithmeticDerivative (primorial n)) =
    (primorial (n+fuel), primorialLog (primorial (n+fuel)),
      arithmeticDerivative (primorial (n+fuel))) := by
  induction fuel generalizing n with
  | zero => simp [advancePrimorial]
  | succ fuel ih =>
    by_cases hp : (n+1).Prime
    · have product : primorial n * (n+1) = primorial (n+1) := by
        rw [primorial_next, if_pos hp]
      have logs := log_primorial_next hp
      have ders := derivative_primorial_next hp
      rw [advancePrimorial, if_pos hp, product, ← logs, ← ders]
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (n+1)
    · have same : primorial (n+1) = primorial n := by rw [primorial_next, if_neg hp]
      rw [advancePrimorial, if_neg hp, ← same]
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (n+1)

end A400171
#print axioms A400171.advancePrimorial_correct
