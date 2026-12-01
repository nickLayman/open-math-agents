import research.KotzigBarePathNearEmbedding
import research.KotzigCategoricalReservoir

/-! # Thinning the near-embedding colour reserve while preserving the coupling -/
namespace KotzigNearPaletteThinning
open Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigExactRequest KotzigStarCore KotzigCategoricalReservoir

theorem thin {n : ℕ} (hn : 0 < n) {A Ω : Type*} [Fintype Ω]
    (G : SimpleGraph A) (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Field n) (g : Ω → A ↪ Host n)
    (a d b q : ℝ) (d1 : d ≤ 1) (b0 : 0 ≤ b) (bd : b ≤ d)
    (vl : HasLaw ρ V (fun _ => a)) (dl : HasLaw ρ D (fun _ => d)) (wl : HasLaw ρ W (rates q q))
    (vd : ∀ w, Disjoint (bitSet (V w)) (verts (W w)))
    (dd : ∀ w, Disjoint (bitSet (D w)) (rainbowPool (W w))) :
    ∃ (θ : Ω × Labels (Fin n) (Fin 1) → ℝ)
      (B : Ω × Labels (Fin n) (Fin 1) → Fin n → Bool),
      (∀ z, 0 ≤ θ z) ∧ (∀ E, prob θ (fun z => E z.1)=prob ρ E) ∧
      HasLaw θ (fun z => V z.1) (fun _ => a) ∧ HasLaw θ B (fun _ => b) ∧
      HasLaw θ (fun z => W z.1) (rates q q) ∧
      (∀ z : Ω × Labels (Fin n) (Fin 1), Disjoint (bitSet (V z.1)) (verts (W z.1))) ∧
      (∀ z, Disjoint (bitSet (B z)) (rainbowPool (W z.1))) ∧
      prob θ (fun z => ¬Core hn (g z.1) G.Adj
        (univ \ (bitSet (V z.1) ∪ verts (W z.1)))
        (univ \ (bitSet (B z) ∪ rainbowPool (W z.1)))) ≤
      prob ρ (fun w => ¬Core hn (g w) G.Adj
        (univ \ (bitSet (V w) ∪ verts (W w)))
        (univ \ (bitSet (D w) ∪ rainbowPool (W w)))) := by
  classical
  obtain ⟨θ,Z,pos,keep,law,sub,_⟩ := KotzigCategoricalReservoir.split ρ nn D (fun _ => d)
    (fun _ : Fin 1 => fun _ => b) (fun _ => d1) (fun _ _ => b0) (fun _ => by simpa using bd) dl
  refine ⟨θ,Z 0,pos,keep,?_,law 0,?_,fun z => vd z.1,fun z => (dd z.1).mono_left (sub 0 z),?_⟩
  · intro E
    exact (keep _).trans (vl E)
  · intro E
    exact (keep _).trans (wl E)
  · rw [← keep (fun w => ¬Core hn (g w) G.Adj
      (univ \ (bitSet (V w) ∪ verts (W w)))
      (univ \ (bitSet (D w) ∪ rainbowPool (W w))))]
    apply prob_mono θ pos
    intro z bad good
    apply bad
    refine ⟨good.1,good.2.1,?_⟩
    intro x y adj
    have old := good.2.2 x y adj
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro used
    exact (mem_sdiff.mp old).2 ((union_subset_union (sub 0 z) (subset_refl _)) used)

end KotzigNearPaletteThinning
