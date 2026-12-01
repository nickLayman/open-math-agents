import research.KotzigAlmostCoverPaths

/-! # Almost-cover paths for an arbitrary palette containing the reservoirs -/
namespace KotzigAlmostCoverPathPalette
open Finset KotzigRandomSwitcher

theorem cover {n l m q δ b : ℕ} (hn : 0 < n)
    (ends : (Fin m × Fin 2) ↪ Fin (2*n+1))
    (X V₀ : Finset (Fin (2*n+1))) (W : Fin l → Finset (Fin (2*n+1)))
    (P D : Finset (Fin n)) (C : Fin l × Fin 2 → Finset (Fin n))
    (contains : univ.biUnion C ∪ D ⊆ P)
    (capacity : (l+1)*q+(univ.biUnion C ∪ D).card ≤ P.card)
    (replete : ∀ d ∈ P, 8*((l+1)*q) < (edges (nd n hn) X X d).card)
    (xw : ∀ j, Disjoint X (W j))
    (small : ∀ j, (W j).card ≤ q+δ)
    (apart : Pairwise (fun j k => Disjoint (W j) (W k)))
    (room : m+l*(3*δ) ≤ q)
    (ready : ∀ j s, KotzigFinishingLaw.middle hn (W j) (C (j,s)) q δ)
    (cc : Pairwise (fun p q => Disjoint (C p) (C q)))
    (dc : Disjoint (univ.biUnion C) D)
    (fresh : Disjoint (X ∪ univ.biUnion W) (univ.image ends))
    (vw : Disjoint (X ∪ univ.biUnion W) V₀)
    (robust : KotzigShortConnections.Robust hn (D.disjSum V₀) b)
    (connectors : 14*m ≤ b) :
    ∃ R : (Fin m × Fin (3*l+7+1)) ↪ Fin (2*n+1),
      (∀ i, R (i,0)=ends (i,0)) ∧ (∀ i, R (i,Fin.last (3*l+7))=ends (i,1)) ∧
      (∀ i (j : Fin (3*l+7+1)), j ≠ 0 → j ≠ Fin.last (3*l+7) → R (i,j) ∈ X ∪ univ.biUnion W ∪ V₀) ∧
      Function.Injective (fun p : Fin m × Fin (3*l+7) => nd n hn (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) ∧
      ∀ i (j : Fin (3*l+7)), nd n hn (R (i,j.castSucc)) (R (i,j.succ)) ∈ P := by
  classical
  let B := P \ (univ.biUnion C ∪ D)
  have cap : (l+1)*q ≤ B.card := by
    have count := card_sdiff_add_card_eq_card contains
    dsimp [B]
    omega
  have bc : Disjoint B (univ.biUnion C) := by
    apply disjoint_left.mpr
    intro d hd hc
    exact (mem_sdiff.mp hd).2 (mem_union_left _ hc)
  have bd : Disjoint B D := by
    apply disjoint_left.mpr
    intro d hd he
    exact (mem_sdiff.mp hd).2 (mem_union_right _ he)
  obtain ⟨R,first,last,inside,rain,palette⟩ := KotzigAlmostCoverPaths.cover hn ends X V₀ W B D C cap
    (fun d hd => replete d (mem_sdiff.mp hd).1) xw small apart room ready bc cc fresh vw
    (disjoint_union_left.mpr ⟨bd,dc⟩) robust connectors
  refine ⟨R,first,last,inside,rain,?_⟩
  intro i j
  rcases mem_union.mp (palette i j) with h|h
  · rcases mem_union.mp h with h|h
    · exact (mem_sdiff.mp h).1
    · exact contains (mem_union_left _ h)
  · exact contains (mem_union_right _ h)

end KotzigAlmostCoverPathPalette
