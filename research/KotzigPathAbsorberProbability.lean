import research.KotzigRandomPathAbsorber
import research.KotzigThresholdDecay

/-! # Quantitative decay for the simultaneous random path absorber -/
namespace KotzigPathAbsorberProbability
open Finset Filter Topology KotzigCoupling KotzigRandomPathAbsorber KotzigThreshold

set_option maxRecDepth 4096 in
theorem uniform_exponential {n : ℕ} (hn : 0 < n) (p q : ℝ)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (m k : ℕ) (room : 290300*m+40000 < 2*n+1)
    (deletions : (k:ℝ) ≤ p^1500*q^694*m/4) :
    mass (rates q p) (fun w => ¬Good hn k w) ≤
      ((2*n+1)^2*n^100:ℕ)*Real.exp (-(p^1500*q^694)*m/4) := by
  apply (uniform_failure hn p q p0 p1 q0 q1 m k room).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply KotzigWeightedBlocks.exponential _ (mul_nonneg (pow_nonneg p0 _) (pow_nonneg q0 _))
    _ k m deletions
  exact (mul_le_mul (pow_le_one₀ p0 p1) (pow_le_one₀ q0 q1)
    (pow_nonneg q0 _) zero_le_one).trans_eq (one_mul 1)

def samples (n : ℕ) : ℕ := n/10000000

theorem packing_room {n : ℕ} (large : 40000 ≤ n) :
    290300*samples n+40000 < 2*n+1 := by
  dsimp [samples]
  omega

theorem sample_lower {n : ℕ} (large : 20000000 ≤ n) :
    (n:ℝ)/20000000 ≤ samples n := by
  have h : n ≤ 20000000*samples n := by dsimp [samples]; omega
  have h' : (n:ℝ) ≤ 20000000*samples n := by exact_mod_cast h
  linarith

noncomputable def error (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((2*n+1)^2*n^100:ℕ)*Real.exp (-s n*samples n/4)

theorem error_nonneg (s : ℕ → ℝ) (n : ℕ) : 0 ≤ error s n := by
  unfold error
  positivity

theorem tendsto_error (C : ℕ) (c : ℝ) (c0 : 0 < c) (s : ℕ → ℝ)
    (lower : ∀ᶠ n in atTop, c/(scale n:ℝ)^C ≤ s n) :
    Tendsto (error s) atTop (𝓝 0) := by
  have limit := (KotzigThresholdDecay.concentration C 102 (c/80000000) (by positivity)).const_mul 9
  simp only [mul_zero] at limit
  apply squeeze_zero' (Eventually.of_forall (error_nonneg s)) _ limit
  filter_upwards [lower,eventually_ge_atTop 20000000] with n hn large
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have s0 : 0 ≤ s n := (by positivity : 0 ≤ c/(scale n:ℝ)^C).trans hn
  have product := mul_le_mul hn (sample_lower large)
    (show (0:ℝ) ≤ (n:ℝ)/20000000 by positivity) s0
  have tail : Real.exp (-s n*samples n/4) ≤
      Real.exp (-(c/80000000)*n/(scale n:ℝ)^C) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -(c/(scale n:ℝ)^C*((n:ℝ)/20000000))/4 := by nlinarith only [product]
      _ = _ := by ring
  have poly : (((2*n+1)^2*n^100:ℕ):ℝ) ≤ 9*(n:ℝ)^102 := by
    push_cast
    calc
      _ ≤ (3*(n:ℝ))^2*(n:ℝ)^100 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
      _ = _ := by ring
  unfold error
  calc
    _ ≤ (9*(n:ℝ)^102)*Real.exp (-(c/80000000)*n/(scale n:ℝ)^C) :=
      mul_le_mul poly tail (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

set_option maxRecDepth 4096 in
theorem survival_lower (A B n : ℕ) (p q : ℝ)
    (hp : 1/(scale n:ℝ)^A ≤ p) (hq : 1/(scale n:ℝ)^B ≤ q) :
    1/(scale n:ℝ)^(A*1500+B*694) ≤ p^1500*q^694 := by
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have p0 : 0 ≤ p := (by positivity : 0 ≤ 1/(scale n:ℝ)^A).trans hp
  calc
    _ = (1/(scale n:ℝ)^A)^1500*(1/(scale n:ℝ)^B)^694 := by
      rw [div_pow,div_pow,one_pow,one_pow,one_div_mul_one_div,← pow_mul,← pow_mul,← pow_add]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hp _)
      (pow_le_pow_left₀ (by positivity) hq _) (by positivity) (pow_nonneg p0 _)

theorem density_decay (A B : ℕ) (p q : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 1/(scale n:ℝ)^A ≤ p n)
    (hq : ∀ᶠ n in atTop, 1/(scale n:ℝ)^B ≤ q n) :
    Tendsto (error (fun n => p n^1500*q n^694)) atTop (𝓝 0) := by
  apply tendsto_error (A*1500+B*694) 1 (by norm_num)
  filter_upwards [hp,hq] with n hn hn'
  exact survival_lower A B n (p n) (q n) hn hn'

end KotzigPathAbsorberProbability
