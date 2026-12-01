import research.KotzigCaseANearScales

/-! # Near-embedding gates with fixed positive reservoir densities -/
namespace KotzigFixedNearScales
open Filter Topology KotzigThreshold KotzigThresholdFractions KotzigCaseANearScales

noncomputable def coefficient (q : ℝ) : ℝ := KotzigCaseANearScales.coefficient*q^18

theorem matching_scale (n : ℕ) (q : ℝ) :
    KotzigMatchingScale.scale (q/((d n)^8:ℕ))=coefficient q/(scale n:ℝ)^18432 := by
  rw [KotzigMatchingScale.formula]
  dsimp [coefficient,KotzigCaseANearScales.coefficient,d]
  push_cast
  simp only [div_pow,← pow_mul]
  ring

theorem gates (q β : ℝ) (q0 : 0 < q) (β0 : 0 < β) : ∀ᶠ n in atTop,
    16 ≤ n ∧ 16 ≤ d n ∧ 65536 ≤ (d n:ℝ)*q^2 ∧ 65536 ≤ β^2*n ∧
    18 ≤ (KotzigMatchingScale.scale (q/((d n)^8:ℕ)))^3*n ∧ 896 ≤ (d n:ℝ)*q^5 := by
  have c0 : 0 < coefficient q := by dsimp [coefficient,KotzigCaseANearScales.coefficient]; positivity
  have grow : Tendsto (fun n => (d n:ℝ)) atTop atTop := by
    simpa only [d,Nat.cast_pow,Function.comp_def] using (tendsto_pow_atTop (by decide : 128 ≠ 0)).comp scale_real_tendsto
  have small := grow.atTop_mul_const (pow_pos q0 2)
  have path := grow.atTop_mul_const (pow_pos q0 5)
  have star : Tendsto (fun n : ℕ => β^2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (pow_pos β0 2)
  have matching : Tendsto (fun n : ℕ => (coefficient q)^3*((n:ℝ)/(scale n:ℝ)^55296)) atTop atTop :=
    (n_div_power 55296).const_mul_atTop (pow_pos c0 3)
  filter_upwards [eventually_ge_atTop 16,scale_tendsto.eventually_ge_atTop 16,
    small.eventually_ge_atTop 65536,star.eventually_ge_atTop 65536,
    matching.eventually_ge_atTop 18,path.eventually_ge_atTop 896] with n hn hd hs ht hm hp
  have dlarge : 16 ≤ d n := hd.trans (by
    change scale n ≤ (scale n)^128
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < scale n) (by decide : 1 ≤ 128))
  refine ⟨hn,dlarge,hs,ht,?_,hp⟩
  rw [matching_scale]
  have eq : (coefficient q/(scale n:ℝ)^18432)^3*n=(coefficient q)^3*((n:ℝ)/(scale n:ℝ)^55296) := by
    simp only [div_pow,← pow_mul]
    ring
  rwa [eq]

end KotzigFixedNearScales
