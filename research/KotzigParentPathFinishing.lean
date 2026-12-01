import research.KotzigPathFinishingProbability
import research.KotzigPathReservoirSplit

/-! # Exact path finishing using the original near-embedding reservoirs -/
namespace KotzigParentPathFinishing
open Finset Filter Topology KotzigThreshold KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigCyclicPrescribed KotzigRainbowPathFamily KotzigPathStageCounts KotzigPathDensityHierarchy

def Finishes {n : ℕ} (hn : 0 < n) (m₁ m₂ m₃ k : ℕ)
    (V : Finset (Host n)) (D : Finset (Fin n)) (W : Fin n ⊕ Host n → Bool) : Prop :=
  ∀ ends : (((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) × Fin 2) ↪ Host n,
    Disjoint (V ∪ bitSet (fun x => W (.inr x))) (univ.image ends) →
    ∀ T : Finset (Fin n), D ∪ rainbowPool W ⊆ T → T.card=(m₁+m₂+m₃)*k →
    ∃ P : Family (KotzigRandomSwitcher.nd n hn) (fun i => ends (i,0)) (fun i => ends (i,1))
      (V ∪ bitSet (fun x => W (.inr x))) k, P.palette=T

theorem of_parts {n m₁ m₂ m₃ k : ℕ} (hn : 0 < n)
    (V : Finset (Host n)) (D : Finset (Fin n)) (W : Fin n ⊕ Host n → Bool)
    (Z : Fin 3 → Fin n ⊕ Host n → Bool) (sub : ∀ i, bitSet (Z i) ⊆ bitSet W)
    (good : KotzigPathFinishingProperty.Finishes hn m₁ m₂ m₃ k V D (Z 0) (Z 1) (Z 2)) :
    Finishes hn m₁ m₂ m₃ k V D W := by
  intro ends fresh T contains total
  have vs (i : Fin 3) : bitSet (fun x => Z i (.inr x)) ⊆ bitSet (fun x => W (.inr x)) := by
    intro x hx
    have h := sub i (show Sum.inr x ∈ bitSet (Z i) by simpa [bitSet] using hx)
    simpa [bitSet] using h
  have cs (i : Fin 3) : rainbowPool (Z i) ⊆ rainbowPool W := by
    intro x hx
    have h := sub i (show Sum.inl x ∈ bitSet (Z i) by simpa [rainbowPool,bitSet] using hx)
    simpa [rainbowPool,bitSet] using h
  have vertices : V ∪ bitSet (fun x => Z 0 (.inr x)) ∪ bitSet (fun x => Z 1 (.inr x)) ∪
      bitSet (fun x => Z 2 (.inr x)) ⊆ V ∪ bitSet (fun x => W (.inr x)) :=
    union_subset (union_subset (union_subset subset_union_left ((vs 0).trans subset_union_right))
      ((vs 1).trans subset_union_right)) ((vs 2).trans subset_union_right)
  have colours : D ∪ rainbowPool (Z 0) ∪ rainbowPool (Z 1) ∪ rainbowPool (Z 2) ⊆ D ∪ rainbowPool W :=
    union_subset (union_subset (union_subset subset_union_left ((cs 0).trans subset_union_right))
      ((cs 1).trans subset_union_right)) ((cs 2).trans subset_union_right)
  obtain ⟨P,palette⟩ := good ends (fresh.mono_left vertices) T (colours.trans contains) total
  exact ⟨⟨P.path,P.first,P.last,fun i j h₀ h₁ => vertices (P.inside i j h₀ h₁),P.rainbow⟩,palette⟩

theorem whp (C : ℕ) (C4 : 4 ≤ C) (p η q : ℝ) (p0 : 0 < p) (p1 : p ≤ 1/2)
    (η0 : 0 < η) (η1 : η ≤ 1) (ηsmall : η ≤ 1/(C:ℝ)) (coverage : 1/(C:ℝ) ≤ p^2/4)
    (q1 : q ≤ 1) (room : 2*η ≤ q) (e : ℝ) (e0 : 0 < e) :
    let β := coverDensity η
    let ξ := slackDensity β
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ k : ℕ,
    0 < k → k ≤ Nat.sqrt (scale n) → Nat.sqrt (scale n) < k+16680 → k%12=7 → 695 ∣ k →
    let s := ⌊ξ*n⌋₊
    let m₂ := smallCount s k
    let m₃ := 3*(⌊absorbFraction η*n⌋₊/(3*k))
    let m₁ := n/(C*k)-m₂-m₃
    ∀ {Ω : Type*} [Fintype Ω], ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
    ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Fin n ⊕ Host n → Bool),
    HasLaw ρ V (fun _ => 2*p) → HasLaw ρ D (fun _ => 3*(1/(C:ℝ))/4) → HasLaw ρ W (rates q q) →
    (∀ ω, Disjoint (bitSet (V ω)) (bitSet (fun x => W ω (.inr x)))) →
    (∀ ω, Disjoint (bitSet (D ω)) (rainbowPool (W ω))) →
    prob ρ (fun ω => ¬Finishes hn m₁ m₂ m₃ k (bitSet (V ω)) (bitSet (D ω)) (W ω)) < e := by
  intro β ξ
  have β0 := (densities η η0 η1).2.2.1
  obtain ⟨ξ0,_,_,budget,_⟩ := budgets η (1/(C:ℝ)) η0 η1 ηsmall
  filter_upwards [KotzigPathFinishingProbability.whp C C4 p η p0 p1 η0 η1 ηsmall coverage e e0] with n good
  intro hn k k0 upper close res dvd s m₂ m₃ m₁ Ω _ ρ nn V D W vl dl wl va ca
  obtain ⟨θ,Z,pos,keep,vl',dl',wl₁,wl₂,wl₃,sub,apart⟩ := KotzigPathReservoirSplit.split ρ nn V D W
    (2*p) (3*(1/(C:ℝ))/4) q (ξ/16) β η q1 (div_nonneg ξ0.le (by norm_num)) β0.le η0.le
    (budget.trans room) vl dl wl va ca
  have bound := good hn k k0 upper close res dvd θ pos (fun z => V z.1) (fun z => D z.1)
    (Z 0) (Z 1) (Z 2) vl' dl' wl₁ wl₂ wl₃ apart
  apply lt_of_le_of_lt _ bound
  rw [← keep]
  apply prob_mono θ pos
  intro z bad done
  exact bad (of_parts hn _ _ _ (fun i => Z i z) (fun i => sub i z) done)

end KotzigParentPathFinishing
