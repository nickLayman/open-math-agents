import research.A400171PrimorialScan
import Mathlib

namespace A400171
open OMA.S_oeis_a400171

/-- Product, primorial logarithm and arithmetic derivative after n. -/
def primorialState : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,0,0)
  | n+1 =>
    let previous := primorialState n
    if (n+1).Prime then
      (previous.1*(n+1), previous.2.1+previous.1, previous.2.2*(n+1)+previous.1)
    else previous

theorem primorialState_correct (n : ℕ) : primorialState n =
    (primorial n, primorialLog (primorial n), arithmeticDerivative (primorial n)) := by
  induction n with
  | zero => simp [primorialState, primorialLog, arithmeticDerivative]
  | succ n ih =>
    by_cases hp : (n+1).Prime
    · simp only [primorialState, ih, if_pos hp]
      rw [log_primorial_next hp, derivative_primorial_next hp, primorial_next, if_pos hp]
    · simp only [primorialState, ih, if_neg hp]
      rw [primorial_next, if_neg hp]

/-- A checkpoint state lets separate kernel certificates cover disjoint
intervals without trusting any externally computed starting values. -/
theorem scanPrimorial_from_state (test : ℕ → ℕ → ℕ → ℕ → Bool) (fuel start : ℕ)
    (checked : scanPrimorial test fuel start (primorialState start).1
      (primorialState start).2.1 (primorialState start).2.2 = true)
    {q : ℕ} (hq : q.Prime) (lower : start < q) (upper : q ≤ start+fuel) :
    test q (primorial q) (primorialLog (primorial q))
      (arithmeticDerivative (primorial q)) = true := by
  rw [primorialState_correct] at checked
  exact scanPrimorial_sound test fuel start checked q hq lower upper

end A400171
#print axioms A400171.primorialState_correct
#print axioms A400171.scanPrimorial_from_state
