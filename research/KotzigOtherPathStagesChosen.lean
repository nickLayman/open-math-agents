import research.KotzigRoundedPathStages

/-! # Small-cover and absorber probabilities with the rounded stage counts -/
namespace KotzigOtherPathStagesChosen
open Finset Filter Topology KotzigThreshold KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigCyclicPrescribed KotzigPathStageCounts KotzigPathDensityHierarchy

theorem small (β : ℝ) (β0 : 0 < β) (β1 : β ≤ 1) (e : ℝ) (e0 : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ k : ℕ,
    0 < k → k ≤ Nat.sqrt (scale n) → Nat.sqrt (scale n) < k+16680 → k%12=7 →
    let s := ⌊slackDensity β*n⌋₊
    ∀ {Ω : Type*} [Fintype Ω], ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
    ∀ w : Ω → Fin n ⊕ Host n → Bool, HasLaw ρ w (rates β β) →
    prob ρ (fun ω => ¬KotzigSmallCoverUniform.Coverable hn (smallCount s k) ((k-3)/4) s (w ω)) < e := by
  have ξ0 : 0 < slackDensity β := div_pos (pow_pos β0 _) (by norm_num)
  filter_upwards [KotzigSmallCoverUniform.whp β β0 β1 e e0,
    KotzigRoundedPathStages.rounding (slackDensity β) 1 ξ0 (by norm_num),
    KotzigInteriorBarePaths.length_growth 24] with n good rounded large
  intro hn k k0 upper close res s Ω _ ρ nn w law
  have ks : k ≤ s := (rounded k k0 upper).1
  obtain ⟨count,capacity,rich,budget⟩ := small_gates hn β β0 β1 (large k close).le ks res
    (Nat.floor_le (mul_nonneg ξ0.le (Nat.cast_nonneg n)))
  exact good hn (smallCount s k) ((k-3)/4) s count capacity rich budget ρ nn w law

theorem absorbing (η : ℝ) (η0 : 0 < η) (η1 : η ≤ 1) (e : ℝ) (e0 : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ k : ℕ,
    0 < k → k ≤ Nat.sqrt (scale n) → k%12=7 → 695 ∣ k →
    let m := 3*(⌊absorbFraction η*n⌋₊/(3*k))
    let r := k/695-1
    let h := (m/3)*(k/695)
    2*coverDensity η*n ≤ (h:ℝ) ∧
      ∀ {Ω : Type*} [Fintype Ω], ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
      ∀ w : Ω → Fin n ⊕ Host n → Bool, HasLaw ρ w (rates η η) →
      prob ρ (fun ω => ¬KotzigAbsorbingUniform.Absorbs hn m r h (w ω)) < e := by
  have a0 := (densities η η0 η1).1
  filter_upwards [KotzigAbsorbingUniform.whp η η0 η1 e e0,
    KotzigRoundedPathStages.rounding 1 (absorbFraction η) (by norm_num) a0] with n good rounded
  intro hn k k0 upper res dvd m r h
  obtain ⟨_,positive,divisible,lower,total⟩ := rounded k k0 upper
  change 0 < m at positive
  change 3 ∣ m at divisible
  change absorbFraction η*n/2 ≤ ((m*k:ℕ):ℝ) at lower
  change ((m*k:ℕ):ℝ) ≤ absorbFraction η*n at total
  obtain ⟨h0,pieces⟩ := KotzigPathParameters.absorber_groups k m res dvd positive divisible
  change 0 < h at h0
  change m*(r+1)=3*h at pieces
  have len : 695*(r+1)=k := (KotzigPathParameters.lengths k res dvd).2.2.2.1
  have hi : ((m*(695*(r+1)):ℕ):ℝ) ≤ absorbFraction η*n := by simpa only [len] using total
  have lo : absorbFraction η*n/2 ≤ ((m*(695*(r+1)):ℕ):ℝ) := by simpa only [len] using lower
  obtain ⟨colours,vertices,budget⟩ := absorber_gates η η0 η1 pieces hi
  refine ⟨absorber_capacity η pieces lo,?_⟩
  intro Ω _ ρ nn w law
  exact good hn m r h h0 pieces colours vertices budget ρ nn w law

end KotzigOtherPathStagesChosen
