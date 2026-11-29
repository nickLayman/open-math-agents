import OMAStatements.S_oeis_a400171
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the largest-prime exponent in the second A400171 reduction step
For fixed prime q at least three and fixed smaller-prime part r, the leading
digit equation admits at most one positive exponent, even without its low-digit
equation. Thus the exponent can be located by monotone comparisons.
-/

namespace A400171
open OMA.S_oeis_a400171

def topDerivative (q r a : ℕ) := q^a * arithmeticDerivative r + r*(a*q^(a-1))

theorem topDerivative_succ (q r a : ℕ) :
    topDerivative q r (a+1) = q*topDerivative q r a + r*q^a := by
  cases a with
  | zero => simp [topDerivative, pow_succ]
  | succ a => simp [topDerivative, pow_succ, Nat.add_mul]; ring

private theorem stays_above {q r w a : ℕ} (hq : 3 ≤ q) (ha : 0 < a)
    (lower : a*w ≤ topDerivative q r a) (b : ℕ) (lt : a < b) :
    (b+1)*w ≤ topDerivative q r b := by
  induction b, lt using Nat.le_induction with
  | base =>
    rw [topDerivative_succ]
    calc
      (a+1+1)*w ≤ (q*a)*w := by
        apply Nat.mul_le_mul_right
        have := Nat.mul_le_mul_right a hq
        omega
      _ = q*(a*w) := Nat.mul_assoc _ _ _
      _ ≤ _ := (Nat.mul_le_mul_left q lower).trans (Nat.le_add_right _ _)
  | succ b hb ih =>
    rw [topDerivative_succ]
    calc
      (b+1+1)*w ≤ (q*(b+1))*w := by
        apply Nat.mul_le_mul_right
        have := Nat.mul_le_mul_right (b+1) hq
        omega
      _ = q*((b+1)*w) := Nat.mul_assoc _ _ _
      _ ≤ _ := (Nat.mul_le_mul_left q ih).trans (Nat.le_add_right _ _)

/-- Once the leading digit reaches the prospective exponent, it strictly exceeds
every larger prospective exponent. -/
theorem unique_top_digit {q r w a b : ℕ} (hq : 3 ≤ q) (hw : 0 < w)
    (ha : 0 < a) (hb : 0 < b) (first : topDerivative q r a / w = a)
    (second : topDerivative q r b / w = b) : a = b := by
  have cannot (a b : ℕ) (apos : 0 < a) (alt : a < b)
      (da : topDerivative q r a / w = a) (db : topDerivative q r b / w = b) : False := by
    have low := (Nat.le_div_iff_mul_le hw).mp da.ge
    have next := (Nat.le_div_iff_mul_le hw).mpr (stays_above hq apos low b alt)
    omega
  rcases lt_trichotomy a b with lt|eq|gt
  · exact False.elim (cannot a b ha lt first second)
  · exact eq
  · exact False.elim (cannot b a hb gt second first)

end A400171
