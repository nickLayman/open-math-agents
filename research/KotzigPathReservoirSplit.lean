import research.KotzigPathFinishingProperty
import research.KotzigCategoricalReservoir

/-! # Three disjoint joint fields inside the near-embedding reserve
The main vertex and colour fields keep their original marginal laws, and
every original event is preserved under projection.
-/
namespace KotzigPathReservoirSplit
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigCategoricalReservoir KotzigPathFinishingProperty

theorem split {n : ℕ} {Ω : Type*} [Fintype Ω]
    (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω)
    (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Fin n ⊕ Host n → Bool)
    (a d q c β η : ℝ) (q1 : q ≤ 1) (c0 : 0 ≤ c) (β0 : 0 ≤ β) (η0 : 0 ≤ η)
    (budget : c+β+η ≤ q)
    (vl : HasLaw ρ V (fun _ => a)) (dl : HasLaw ρ D (fun _ => d)) (wl : HasLaw ρ W (rates q q))
    (va : ∀ ω, Disjoint (bitSet (V ω)) (bitSet (fun x => W ω (.inr x))))
    (ca : ∀ ω, Disjoint (bitSet (D ω)) (rainbowPool (W ω))) :
    ∃ (θ : Ω × Labels (Fin n ⊕ Host n) (Fin 3) → ℝ)
      (Z : Fin 3 → Ω × Labels (Fin n ⊕ Host n) (Fin 3) → Fin n ⊕ Host n → Bool),
      (∀ z, 0 ≤ θ z) ∧ (∀ E, prob θ (fun z => E z.1)=prob ρ E) ∧
      HasLaw θ (fun z => V z.1) (fun _ => a) ∧ HasLaw θ (fun z => D z.1) (fun _ => d) ∧
      HasLaw θ (Z 0) (rates c c) ∧ HasLaw θ (Z 1) (rates β β) ∧ HasLaw θ (Z 2) (rates η η) ∧
      (∀ i z, bitSet (Z i z) ⊆ bitSet (W z.1)) ∧
      ∀ z, Separated (bitSet (V z.1)) (bitSet (D z.1)) (Z 0 z) (Z 1 z) (Z 2 z) := by
  classical
  let rate : Fin 3 → ℝ := ![c,β,η]
  let r (i : Fin 3) := rates (K:=Fin n) (V:=Host n) (rate i) (rate i)
  obtain ⟨θ,Z,pos,keep,law,sub,apart⟩ := KotzigCategoricalReservoir.split ρ nn W (rates q q) r
    (fun i => by cases i <;> exact q1)
    (fun i x => by fin_cases i <;> cases x <;> first | exact c0 | exact β0 | exact η0)
    (fun x => by cases x <;> simpa [r,rate,rates,Fin.sum_univ_succ,add_assoc] using budget) wl
  refine ⟨θ,Z,pos,keep,?_,?_,law 0,law 1,law 2,sub,?_⟩
  · intro E
    exact (keep _).trans (vl E)
  · intro E
    exact (keep _).trans (dl E)
  · intro z
    have vs (i : Fin 3) : bitSet (fun x => Z i z (.inr x)) ⊆ bitSet (fun x => W z.1 (.inr x)) := by
      intro x hx
      have h := sub i z (show Sum.inr x ∈ bitSet (Z i z) by simpa [bitSet] using hx)
      simpa [bitSet] using h
    have cs (i : Fin 3) : rainbowPool (Z i z) ⊆ rainbowPool (W z.1) := by
      intro x hx
      have h := sub i z (show Sum.inl x ∈ bitSet (Z i z) by simpa [rainbowPool,bitSet] using hx)
      simpa [rainbowPool,bitSet] using h
    have vv (i j : Fin 3) (ne : i ≠ j) :
        Disjoint (bitSet (fun x => Z i z (.inr x))) (bitSet (fun x => Z j z (.inr x))) := by
      apply disjoint_left.mpr
      intro x hi hj
      exact disjoint_left.mp (apart z ne)
        (show Sum.inr x ∈ bitSet (Z i z) by simpa [bitSet] using hi)
        (show Sum.inr x ∈ bitSet (Z j z) by simpa [bitSet] using hj)
    have cc (i j : Fin 3) (ne : i ≠ j) : Disjoint (rainbowPool (Z i z)) (rainbowPool (Z j z)) := by
      apply disjoint_left.mpr
      intro x hi hj
      exact disjoint_left.mp (apart z ne)
        (show Sum.inl x ∈ bitSet (Z i z) by simpa [rainbowPool,bitSet] using hi)
        (show Sum.inl x ∈ bitSet (Z j z) by simpa [rainbowPool,bitSet] using hj)
    refine ⟨(va z.1).mono_right (vs 0),(ca z.1).mono_right (cs 0),?_,cc 1 2 (by decide),?_,?_⟩
    · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
        ⟨(ca z.1).mono_right (cs 1),(ca z.1).mono_right (cs 2)⟩,
        disjoint_union_right.mpr ⟨cc 0 1 (by decide),cc 0 2 (by decide)⟩⟩
    · exact disjoint_union_left.mpr ⟨(va z.1).mono_right (vs 1),vv 0 1 (by decide)⟩
    · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨(va z.1).mono_right (vs 2),vv 0 2 (by decide)⟩,vv 1 2 (by decide)⟩

end KotzigPathReservoirSplit
