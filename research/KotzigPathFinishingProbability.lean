import research.KotzigPathFinishingProperty
import research.KotzigAlmostCoverChosen
import research.KotzigOtherPathStagesChosen

/-! # Simultaneous exact path finishing for all endpoints and palettes -/
namespace KotzigPathFinishingProbability
open Finset Filter Topology KotzigThreshold KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigCyclicPrescribed KotzigPathStageCounts KotzigPathDensityHierarchy KotzigPathFinishingProperty

theorem whp (C : ℕ) (C4 : 4 ≤ C) (p η : ℝ) (p0 : 0 < p) (p1 : p ≤ 1/2)
    (η0 : 0 < η) (η1 : η ≤ 1) (ηsmall : η ≤ 1/(C:ℝ)) (coverage : 1/(C:ℝ) ≤ p^2/4)
    (e : ℝ) (e0 : 0 < e) :
    let β := coverDensity η
    let ξ := slackDensity β
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ k : ℕ,
    0 < k → k ≤ Nat.sqrt (scale n) → Nat.sqrt (scale n) < k+16680 → k%12=7 → 695 ∣ k →
    let s := ⌊ξ*n⌋₊
    let m₂ := smallCount s k
    let m₃ := 3*(⌊absorbFraction η*n⌋₊/(3*k))
    let m₁ := n/(C*k)-m₂-m₃
    ∀ {Ω : Type*} [Fintype Ω], ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
    ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool)
      (w₁ w₂ w₃ : Ω → Fin n ⊕ Host n → Bool),
    HasLaw ρ V (fun _ => 2*p) → HasLaw ρ D (fun _ => 3*(1/(C:ℝ))/4) →
    HasLaw ρ w₁ (rates (ξ/16) (ξ/16)) → HasLaw ρ w₂ (rates β β) → HasLaw ρ w₃ (rates η η) →
    (∀ ω, Separated (bitSet (V ω)) (bitSet (D ω)) (w₁ ω) (w₂ ω) (w₃ ω)) →
    prob ρ (fun ω => ¬Finishes hn m₁ m₂ m₃ k (bitSet (V ω)) (bitSet (D ω)) (w₁ ω) (w₂ ω) (w₃ ω)) < e := by
  intro β ξ
  have C0 : 0 < C := by omega
  obtain ⟨a0,_,β0,β1⟩ := densities η η0 η1
  obtain ⟨ξ0,ξsmall,partitionBudget,_,paletteBudget⟩ := budgets η (1/(C:ℝ)) η0 η1 ηsmall
  change 0 < β at β0
  change β ≤ 1 at β1
  change 0 < ξ at ξ0
  change ξ ≤ (1/(C:ℝ))/1000 at ξsmall
  change 6*ξ+absorbFraction η ≤ (1/(C:ℝ))/4 at partitionBudget
  change 5*ξ ≤ β/4 at paletteBudget
  have sixth : 0 < e/6 := by positivity
  have tailLimit : Tendsto (fun n : ℕ => Real.exp (-β*n/4)) atTop (𝓝 0) := by
    have lim := KotzigThresholdTails.concentration 0 0 0 (β/4) (div_pos β0 (by norm_num))
    apply lim.congr
    intro n
    simp only [pow_zero,mul_one,one_mul,div_one]
    congr 1
    ring
  filter_upwards [KotzigAlmostCoverChosen.whp C C4 p ξ p0 p1 ξ0 ξsmall coverage (e/6) sixth,
    KotzigOtherPathStagesChosen.small β β0 β1 (e/6) sixth,
    KotzigOtherPathStagesChosen.absorbing η η0 η1 (e/6) sixth,
    KotzigRoundedPathStages.rounding ξ (absorbFraction η) ξ0 a0,
    KotzigRoundedPathStages.selected_lower C C0,KotzigInteriorBarePaths.length_growth 24,
    tailLimit.eventually_lt_const sixth] with n almost small absorbing rounding selected large tailSmall
  intro hn k k0 upper close res dvd s m₂ m₃ m₁ Ω _ ρ nn V D w₁ w₂ w₃ vl dl wl₁ wl₂ wl₃ sep
  classical
  let h := (m₃/3)*(k/695)
  have nr : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have ks : k ≤ s := (rounding k k0 upper).1
  have k24 : 24 ≤ k := (large k close).le
  have cost₂ : m₂*k ≤ 6*s := (small_counts s k k24 ks res).2.1
  have cost₃ : ((m₃*k:ℕ):ℝ) ≤ absorbFraction η*n := (rounding k k0 upper).2.2.2.2
  have slack : (s:ℝ) ≤ ξ*n := Nat.floor_le (mul_nonneg ξ0.le nr)
  obtain ⟨_,_,firstCoverage⟩ := KotzigRoundedPathStages.partition k0 C0 ξ (absorbFraction η)
    (by simpa only [div_div,mul_comm] using partitionBudget) (selected k k0 upper) cost₂ slack cost₃
  change (1/(2*(C:ℝ)))*n ≤ ((m₁*k:ℕ):ℝ) at firstCoverage
  have firstCount : m₁ ≤ n/(C*k) := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have first := almost hn m₁ k k0 upper close res firstCount firstCoverage ρ nn V D w₁ vl dl wl₁
    (fun ω => (sep ω).1) (fun ω => (sep ω).2.1)
  have second := small hn k k0 upper close res ρ nn w₂ wl₂
  obtain ⟨capacity,third⟩ := absorbing hn k k0 upper res dvd
  change 2*β*n ≤ (h:ℝ) at capacity
  have last := third ρ nn w₃ wl₃
  let bad : Fin 5 → Ω → Prop := ![
    fun ω => ¬KotzigAlmostCoverUniform.Coverable hn m₁ s ((k-7)/3) (bitSet (V ω)) (bitSet (D ω)) (w₁ ω),
    fun ω => ¬KotzigSmallCoverUniform.Coverable hn m₂ ((k-3)/4) s (w₂ ω),
    fun ω => ¬KotzigAbsorbingUniform.Absorbs hn m₃ (k/695-1) h (w₃ ω),
    fun ω => ((rainbowPool (w₂ ω)).card:ℝ) < β*n/4,
    fun ω => 2*β*n < ((rainbowPool (w₂ ω)).card:ℝ)]
  have paletteLo : prob ρ (bad 3) ≤ Real.exp (-β*n/4) := by
    apply (wl₂ (fun z => ((rainbowPool z).card:ℝ) < β*n/4)).trans_le
    simpa only [Fintype.card_fin] using (size_tails (K:=Fin n) (V:=Host n) β β β0.le β0.le β1 β1).1
  have paletteHi : prob ρ (bad 4) ≤ Real.exp (-β*n/4) := by
    apply (wl₂ (fun z => 2*β*n < ((rainbowPool z).card:ℝ))).trans_le
    simpa only [Fintype.card_fin] using (size_tails (K:=Fin n) (V:=Host n) β β β0.le β0.le β1 β1).2
  have per (i : Fin 5) : prob ρ (bad i) ≤ e/6 := by
    fin_cases i
    · exact first.le
    · exact second.le
    · exact last.le
    · exact paletteLo.trans tailSmall.le
    · exact paletteHi.trans tailSmall.le
  have bound : prob ρ (fun ω => ∃ i, bad i ω) ≤ 5*(e/6) := by
    have all := union_bound univ ρ (fun ω _ => nn ω) univ bad (e/6) (fun i _ => per i)
    have eq : prob ρ (fun ω => ∃ i, bad i ω) =
        ∑ ω ∈ univ, if ∃ i ∈ (univ : Finset (Fin 5)), bad i ω then ρ ω else 0 := by
      unfold prob
      apply sum_congr rfl
      intro ω _
      by_cases h : ∃ i, bad i ω
      · have h' : ∃ i ∈ (univ : Finset (Fin 5)), bad i ω := by simpa only [mem_univ,true_and] using h
        simp only [if_pos h,if_pos h']
      · have h' : ¬∃ i ∈ (univ : Finset (Fin 5)), bad i ω := by simpa only [mem_univ,true_and] using h
        simp only [if_neg h,if_neg h']
    rw [eq]
    simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using all
  have sub : prob ρ (fun ω => ¬Finishes hn m₁ m₂ m₃ k (bitSet (V ω)) (bitSet (D ω))
      (w₁ ω) (w₂ ω) (w₃ ω)) ≤ prob ρ (fun ω => ∃ i, bad i ω) := by
    apply prob_mono ρ nn
    intro ω fails
    by_contra! good
    have low : β*n/4 ≤ ((rainbowPool (w₂ ω)).card:ℝ) := le_of_not_gt (good 3)
    have high : ((rainbowPool (w₂ ω)).card:ℝ) ≤ 2*β*n := le_of_not_gt (good 4)
    have colourLower : 5*s ≤ (rainbowPool (w₂ ω)).card := by
      have budget := mul_le_mul_of_nonneg_right paletteBudget nr
      have result : (5:ℝ)*s ≤ ((rainbowPool (w₂ ω)).card:ℝ) := by linarith only [slack,budget,low]
      exact_mod_cast result
    have colourUpper : (rainbowPool (w₂ ω)).card ≤ h := by exact_mod_cast high.trans capacity
    obtain ⟨_,_,ce,be,uw,uwz⟩ := sep ω
    apply fails
    exact of_stages hn k24 ks res dvd _ _ _ _ _ (not_not.mp (good 0)) (not_not.mp (good 1))
      (not_not.mp (good 2)) ce be uw uwz colourLower colourUpper
  exact (sub.trans bound).trans_lt (by linarith only [e0])

end KotzigPathFinishingProbability
