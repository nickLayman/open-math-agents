import research.KotzigRoundedPathStages

/-! # The chosen three path-stage counts sum to the selected path count -/
namespace KotzigPathStagePartition
open Filter Topology KotzigThreshold KotzigPathDensityHierarchy KotzigPathStageCounts

theorem chosen (C : ℕ) (C0 : 0 < C) (η : ℝ) (η0 : 0 < η) (η1 : η ≤ 1)
    (ηsmall : η ≤ 1/(C:ℝ)) :
    let β := coverDensity η
    let ξ := slackDensity β
    ∀ᶠ n in atTop, ∀ k : ℕ, 0 < k → k ≤ Nat.sqrt (scale n) →
      Nat.sqrt (scale n) < k+16680 → k%12=7 →
      let s := ⌊ξ*n⌋₊
      let m₂ := smallCount s k
      let m₃ := 3*(⌊absorbFraction η*n⌋₊/(3*k))
      (n/(C*k)-m₂-m₃)+m₂+m₃=n/(C*k) := by
  intro β ξ
  have a0 := (densities η η0 η1).1
  obtain ⟨ξ0,_,budget,_,_⟩ := budgets η (1/(C:ℝ)) η0 η1 ηsmall
  change 0 < ξ at ξ0
  filter_upwards [KotzigRoundedPathStages.rounding ξ (absorbFraction η) ξ0 a0,
    KotzigRoundedPathStages.selected_lower C C0,KotzigInteriorBarePaths.length_growth 24]
    with n rounding selected large
  intro k k0 upper close res s m₂ m₃
  have ks : k ≤ s := (rounding k k0 upper).1
  have k24 : 24 ≤ k := (large k close).le
  have cost₂ : m₂*k ≤ 6*s := (small_counts s k k24 ks res).2.1
  have cost₃ : ((m₃*k:ℕ):ℝ) ≤ absorbFraction η*n := (rounding k k0 upper).2.2.2.2
  have slack : (s:ℝ) ≤ ξ*n := Nat.floor_le (mul_nonneg ξ0.le (Nat.cast_nonneg n))
  exact (KotzigRoundedPathStages.partition k0 C0 ξ (absorbFraction η)
    (by simpa only [div_div,mul_comm] using budget) (selected k k0 upper) cost₂ slack cost₃).2.1

end KotzigPathStagePartition
