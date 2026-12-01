import research.A400171PrimorialScan
import research.A400171PrimorialAdvance

namespace A400171

/-- The minimum-factor test avoids the default bounded-universal primality
instance during kernel evaluation. -/
def scanPrimorialFast (test : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | fuel+1, n, product, log, derivative =>
    if 2 ≤ n+1 ∧ (n+1).minFac = n+1 then
      test (n+1) (product*(n+1)) (log+product) (derivative*(n+1)+product) &&
        scanPrimorialFast test fuel (n+1) (product*(n+1)) (log+product) (derivative*(n+1)+product)
    else scanPrimorialFast test fuel (n+1) product log derivative

theorem scanPrimorialFast_eq (test : ℕ → ℕ → ℕ → ℕ → Bool) (fuel : ℕ) :
    ∀ n product log derivative,
    scanPrimorialFast test fuel n product log derivative =
      scanPrimorial test fuel n product log derivative := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro n product log derivative
    simp only [scanPrimorialFast, scanPrimorial, ← Nat.prime_def_minFac, ih]

def advancePrimorialFast : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, product, log, derivative => (product,log,derivative)
  | fuel+1, n, product, log, derivative =>
    if 2 ≤ n+1 ∧ (n+1).minFac = n+1 then
      advancePrimorialFast fuel (n+1) (product*(n+1)) (log+product) (derivative*(n+1)+product)
    else advancePrimorialFast fuel (n+1) product log derivative

theorem advancePrimorialFast_eq (fuel : ℕ) : ∀ n product log derivative,
    advancePrimorialFast fuel n product log derivative =
      advancePrimorial fuel n product log derivative := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro n product log derivative
    simp only [advancePrimorialFast, advancePrimorial, ← Nat.prime_def_minFac, ih]

end A400171
#print axioms A400171.scanPrimorialFast_eq
#print axioms A400171.advancePrimorialFast_eq
