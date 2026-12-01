import research.KotzigAlmostCoverAllocation
import research.KotzigInteriorBarePaths

/-! # Inverse-threshold lower bounds for the almost-cover densities -/
namespace KotzigAlmostCoverScales
open Filter Topology KotzigThreshold KotzigThresholdFractions KotzigAlmostCoverBudget

theorem slack (ξ : ℝ) (ξ0 : 0 < ξ) : ∀ᶠ n : ℕ in atTop,
    n/scale n ≤ ⌊ξ*n⌋₊ ∧ ∀ l : ℕ, l ≤ scale n →
      1/(scale n:ℝ)^5 ≤ (loss ⌊ξ*n⌋₊ l:ℝ)/n := by
  filter_upwards [(inverse_power 1 (by decide) 1).eventually_le_const ξ0,loss_lower 1] with n low losses
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have rate : 1/(scale n:ℝ) ≤ ξ := by simpa only [pow_one] using low
  have raw : ((n/scale n:ℕ):ℝ)*(scale n:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (scale n)
  have count : n/scale n ≤ ⌊ξ*n⌋₊ := by
    apply Nat.le_floor
    have first := (le_div_iff₀ D0).mpr raw
    have last := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α:=ℝ) n)
    rw [one_div_mul_eq_div] at last
    exact first.trans last
  refine ⟨count,fun l layers => ?_⟩
  simpa only [pow_one] using (losses ⌊ξ*n⌋₊ l (by simpa using count) layers).2

theorem capacity_lower (C : ℕ) (C0 : 0 < C) : ∀ᶠ n : ℕ in atTop,
    ∀ m s l k : ℕ, k ≤ scale n →
    (1/(2*(C:ℝ)))*n ≤ ((m*k:ℕ):ℝ) →
      1/(scale n:ℝ)^2 ≤ (capacity m s l:ℝ)/n := by
  filter_upwards [scale_tendsto.eventually_ge_atTop (2*C),eventually_ge_atTop 1] with n large n1
  intro m s l k layers covered
  have nr : (0:ℝ) < n := by exact_mod_cast n1
  have cr : (0:ℝ) < C := by exact_mod_cast C0
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have count : (n:ℝ) ≤ 2*C*((m:ℝ)*k) := by
    have h : (n:ℝ)/(2*C) ≤ (m:ℝ)*k := by simpa only [Nat.cast_mul,one_div_mul_eq_div] using covered
    have h' := (div_le_iff₀ (by positivity : (0:ℝ) < 2*C)).mp h
    nlinarith only [h']
  have step : 2*C*((m:ℝ)*k) ≤ (scale n:ℝ)^2*m := by
    have kl : (k:ℝ) ≤ scale n := by exact_mod_cast layers
    have cc : (2:ℝ)*C ≤ scale n := by exact_mod_cast large
    have h := mul_le_mul cc kl (Nat.cast_nonneg (α:=ℝ) k) D0.le
    have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) m)
    nlinarith only [h']
  have mq : (m:ℝ) ≤ capacity m s l := by exact_mod_cast Nat.le_add_right m (3*l*loss s l)
  have bound := mul_le_mul_of_nonneg_left mq (pow_nonneg D0.le 2)
  apply (div_le_div_iff₀ (pow_pos D0 2) nr).mpr
  nlinarith only [count,step,bound]

theorem connectors (ξ : ℝ) (ξ0 : 0 < ξ) (ξ1 : ξ ≤ 1) (C : ℕ) (C0 : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ m l k : ℕ,
    Nat.sqrt (scale n) < k+16680 → m ≤ n/(C*k) → l ≤ scale n →
    1/(scale n:ℝ) ≤ ξ/16 ∧ ξ/16 ≤ 1 ∧
      1/(scale n:ℝ)^2 ≤ ξ/(128*((l:ℝ)+1)) ∧ ξ/(128*((l:ℝ)+1)) ≤ 1 ∧
      (14*m:ℕ) ≤ (ξ/16)^5*(n:ℝ)/128 := by
  filter_upwards [(inverse_power 1 (by decide) 1).eventually_le_const (by positivity : (0:ℝ) < ξ/16),
    scale_real_tendsto.eventually_ge_atTop (256/ξ),
    KotzigInteriorBarePaths.sparse C C0 ((ξ/16)^5/1792) (by positivity),
    eventually_ge_atTop 1] with n low big sparse n1
  intro m l k close count layers
  have nr : (0:ℝ) < n := by exact_mod_cast n1
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have D1 : (1:ℝ) ≤ scale n := by exact_mod_cast scale_pos n
  have lr : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have lu : (l:ℝ) ≤ scale n := by exact_mod_cast layers
  have den : 0 < 128*((l:ℝ)+1) := by positivity
  have rate : 256 ≤ ξ*(scale n:ℝ) := by
    have h := (div_le_iff₀ ξ0).mp big
    linarith only [h]
  have product := mul_le_mul_of_nonneg_right rate D0.le
  have tlo : 1/(scale n:ℝ)^2 ≤ ξ/(128*((l:ℝ)+1)) := by
    apply (div_le_div_iff₀ (pow_pos D0 2) den).mpr
    nlinarith only [product,lu,D1]
  have thi : ξ/(128*((l:ℝ)+1)) ≤ 1 := (div_le_iff₀ den).mpr (by linarith only [ξ1,lr])
  have small : (m:ℝ)/n < (ξ/16)^5/1792 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast count) nr.le).trans_lt (sparse k close)
  have bound := (div_lt_iff₀ nr).mp small
  refine ⟨by simpa only [pow_one] using low,by linarith only [ξ1],tlo,thi,?_⟩
  push_cast
  linarith only [bound]

end KotzigAlmostCoverScales
