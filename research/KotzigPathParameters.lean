import research.KotzigThresholdFractions

/-! # Integer parameters for the three path constructions
The identities hold for every admissible catalogue length. Absorber path
counts are rounded to a multiple of three, losing at most two paths.
-/
namespace KotzigPathParameters
open Filter Topology KotzigThreshold KotzigThresholdFractions

theorem lengths (k : ℕ) (res : k%12=7) (dvd : 695 ∣ k) :
    3475 ≤ k ∧ 4*((k-3)/4)+3=k ∧ 3*((k-7)/3)+7=k ∧
      695*((k/695-1)+1)=k ∧ k/695%12=5 := by
  have eq := Nat.mul_div_cancel' dvd
  omega

theorem absorber_groups (k m : ℕ) (res : k%12=7) (dvd : 695 ∣ k)
    (m0 : 0 < m) (divisible : 3 ∣ m) :
    0 < (m/3)*(k/695) ∧ m*((k/695-1)+1)=3*((m/3)*(k/695)) := by
  obtain ⟨large,_,_,eq,_⟩ := lengths k res dvd
  have count := Nat.mul_div_cancel' divisible
  have pos : 0 < k/695 := by omega
  constructor
  · exact Nat.mul_pos (by omega) pos
  · rw [show k/695-1+1=k/695 by omega,← mul_assoc,count]

theorem partition (M a b : ℕ) (room : a+b ≤ M) :
    (M-a-3*(b/3))+a+3*(b/3)=M ∧
      3*(b/3) ≤ b ∧ b ≤ 3*(b/3)+2 ∧ 3 ∣ 3*(b/3) := by
  omega

theorem length_growth (M : ℕ) : ∀ᶠ n in atTop,
    ∀ k : ℕ, Nat.sqrt (scale n) < k+8340 → M < k := by
  filter_upwards [scale_tendsto.eventually_ge_atTop ((M+8340)^2)] with n h
  have low := Nat.le_sqrt'.mpr h
  intro k close
  omega

theorem path_count_growth (M : ℕ) : ∀ᶠ n in atTop,
    ∀ k : ℕ, 0 < k → k ≤ Nat.sqrt (scale n) → M ≤ n/(6400*k) := by
  filter_upwards [(quotient 2).eventually_ge_atTop M,
    scale_tendsto.eventually_ge_atTop 6400] with n count large
  intro k k0 upper
  have ku : k ≤ scale n := by
    have sq := Nat.sqrt_le (scale n)
    nlinarith
  have den : 6400*k ≤ (scale n)^2 := by nlinarith
  have bound := (Nat.le_div_iff_mul_le (pow_pos (scale_pos n) 2)).mp count
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 6400*k)).mpr
  exact (Nat.mul_le_mul_left M den).trans bound

/-- The rounded number of bare paths still covers a fixed positive fraction. -/
theorem covered_fraction (n k : ℕ) (n0 : 0 < n) (k0 : 0 < k)
    (count : 0 < n/(6400*k)) :
    1/12800 ≤ ((n/(6400*k):ℕ):ℝ)*k/n ∧
      ((n/(6400*k):ℕ):ℝ)*k/n ≤ 1/6400 := by
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  have low : n < (n/(6400*k)+1)*(6400*k) := by
    have rem := Nat.mod_lt n (by omega : 0 < 6400*k)
    have eq := Nat.div_add_mod n (6400*k)
    nlinarith
  have upper : (n/(6400*k))*(6400*k) ≤ n := Nat.div_mul_le_self ..
  have qr : (1:ℝ) ≤ (n/(6400*k):ℕ) := by exact_mod_cast count
  have kr : (0:ℝ) < k := by exact_mod_cast k0
  have lo : (n:ℝ) < ((n/(6400*k):ℕ)+1)*(6400*k) := by exact_mod_cast low
  have hi : ((n/(6400*k):ℕ):ℝ)*(6400*k) ≤ n := by exact_mod_cast upper
  constructor
  · apply (le_div_iff₀ nr).mpr
    have prod := mul_le_mul_of_nonneg_right qr kr.le
    nlinarith
  · apply (div_le_iff₀ nr).mpr
    nlinarith

end KotzigPathParameters
