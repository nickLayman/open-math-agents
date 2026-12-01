import research.KotzigFixedNearScales
import research.KotzigThresholdTails
import research.KotzigAnchoredCompletionFinite

/-! # Vanishing near-embedding error at fixed positive densities -/
namespace KotzigFixedNearError
open Filter Topology KotzigThreshold KotzigCaseANearScales KotzigAnchoredCompletionFinite

noncomputable def error (q β : ℝ) (n : ℕ) : ℝ :=
  (14*(n:ℝ)+4)*Real.exp (-q^2*n/(131072*(d n:ℝ)^12))+
  (2*Real.exp (-(β^2/1048576)^2*n)+n*Real.exp (-(β/16)^2*d n))+
  2*matchingError n ((d n)^8) q+(2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64)

theorem matching_error (q : ℝ) (q0 : 0 < q) :
    Tendsto (fun n => matchingError n ((d n)^8) q) atTop (𝓝 0) := by
  let c := KotzigFixedNearScales.coefficient q
  have c0 : 0 < c := by dsimp [c,KotzigFixedNearScales.coefficient,coefficient]; positivity
  have reg := KotzigThresholdTails.regularity 55296 1024 (c^3/54) (by positivity)
  have res := KotzigThresholdTails.linear_concentration 2048 1024 (q^2/8) (by positivity)
  have total := (reg.const_mul 4).add (res.const_mul 2)
  simp only [mul_zero,add_zero] at total
  apply total.congr
  intro n
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have κ : (KotzigMatchingScale.scale (q/((d n)^8:ℕ)))^3/54=(c^3/54)/(scale n:ℝ)^55296 := by
    rw [KotzigFixedNearScales.matching_scale]
    simp only [div_pow,← pow_mul]
    dsimp only [c]
    ring
  have reserve : -((q/((d n)^8:ℕ))*(q/((d n)^8:ℕ))*n)/8=
      -(q^2/8)*n/(scale n:ℝ)^2048 := by
    dsimp [d]
    push_cast
    simp only [← pow_mul]
    field_simp
    <;> ring
  unfold matchingError
  simp only [κ,reserve]
  simp only [d,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,← pow_mul]
  ring

theorem exponents (n : ℕ) (q β : ℝ) :
    -q^2*n/(131072*(d n:ℝ)^12)=-(q^2/131072)*n/(scale n:ℝ)^1536 ∧
    -(β^2/1048576)^2*n=-(β^4/(1048576^2))*n/(scale n:ℝ)^0 ∧
    -(β/16)^2*d n=-(β^2/256)*(scale n:ℝ)^128 ∧
    1-q^5*n/64=1-(q^5/64)*n/(scale n:ℝ)^0 := by
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  dsimp [d]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem tendsto_error (q β : ℝ) (q0 : 0 < q) (β0 : 0 < β) :
    Tendsto (error q β) atTop (𝓝 0) := by
  have s1 := KotzigThresholdDecay.concentration 1536 1 (q^2/131072) (by positivity)
  have s0 := KotzigThresholdDecay.concentration 1536 0 (q^2/131072) (by positivity)
  have small := (s1.const_mul 14).add (s0.const_mul 4)
  have star := KotzigThresholdDecay.concentration 0 0 (β^4/(1048576^2)) (by positivity)
  have leaves := KotzigThresholdTails.stars 128 1 (by decide) (β^2/256) (by positivity)
  have p2 := KotzigThresholdDecay.concentration 0 2 (q^5/64) (by positivity)
  have p1 := KotzigThresholdDecay.concentration 0 1 (q^5/64) (by positivity)
  have p0 := KotzigThresholdDecay.concentration 0 0 (q^5/64) (by positivity)
  have path := (((p2.const_mul 4).add (p1.const_mul 4)).add p0).const_mul (Real.exp 1)
  have total := ((small.add ((star.const_mul 2).add leaves)).add ((matching_error q q0).const_mul 2)).add path
  simp only [mul_zero,add_zero] at total
  apply total.congr
  intro n
  unfold error
  rw [(exponents n q β).1,(exponents n q β).2.1,(exponents n q β).2.2.1,(exponents n q β).2.2.2]
  have pathid : Real.exp (1-(q^5/64)*n/(scale n:ℝ)^0) =
      Real.exp 1*Real.exp (-(q^5/64)*n/(scale n:ℝ)^0) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [pathid]
  simp only [pow_zero,pow_one,one_mul]
  ring

end KotzigFixedNearError
