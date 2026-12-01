import research.KotzigSmallColourPaths

/-! # Cover a small colour set by simultaneous equal-length rainbow paths -/
namespace KotzigSmallColourCover
open Finset KotzigRandomSwitcher

theorem pad {I K : Type*} [Fintype I] [DecidableEq K] (C A : Finset K)
    (small : C.card ≤ Fintype.card I) (room : Fintype.card I ≤ (C ∪ A).card) :
    ∃ c : I ↪ K, C ⊆ univ.image c ∧ univ.image c ⊆ C ∪ A := by
  classical
  obtain ⟨S,cs,sa,size⟩ := exists_subsuperset_card_eq subset_union_left small room
  let ix : I ≃ S := Fintype.equivOfCardEq (by simpa using size.symm)
  let c : I ↪ K := ix.toEmbedding.trans (Function.Embedding.subtype _)
  have image : univ.image c=S := by
    ext d
    constructor
    · intro hd
      obtain ⟨i,_,rfl⟩ := mem_image.mp hd
      exact (ix i).property
    · intro hd
      exact mem_image.mpr ⟨ix.symm ⟨d,hd⟩,mem_univ _,by simp [c]⟩
  exact ⟨c,image.symm ▸ cs,image.symm ▸ sa⟩

theorem cover {n r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 0 < n) (ends : (I × Fin 2) ↪ Fin (2*n+1))
    (C C₁ C₂ : Finset (Fin n)) (V₁ V₂ : Finset (Fin (2*n+1))) (b : ℕ)
    (small : C.card ≤ Fintype.card (I × Fin r))
    (capacity : Fintype.card (I × Fin r) ≤ (C ∪ C₁).card)
    (replete : ∀ d ∈ C ∪ C₁, ((univ.image ends).card+2*Fintype.card (I × Fin r))*4 <
      (edges (nd n hn) V₁ V₁ d).card)
    (separate : Disjoint (C ∪ C₁) C₂)
    (robust : KotzigShortConnections.Robust hn (C₂.disjSum V₂) b)
    (room : 7*Fintype.card (I × Fin (r+1)) ≤ b) :
    ∃ R : (I × Fin (4*r+4)) ↪ Fin (2*n+1),
      (∀ i, R (i,0)=ends (i,0)) ∧ (∀ i, R (i,Fin.last (4*r+3))=ends (i,1)) ∧
      (∀ i (j : Fin (4*r+4)), j ≠ 0 → j ≠ Fin.last (4*r+3) → R (i,j) ∈ V₁ ∪ V₂) ∧
      Function.Injective (fun p : I × Fin (4*r+3) => nd n hn (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) ∧
      (univ.image (fun p : I × Fin (4*r+3) => nd n hn (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) ⊆ C ∪ C₁ ∪ C₂) ∧
      C ⊆ univ.image (fun p : I × Fin (4*r+3) => nd n hn (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) := by
  classical
  obtain ⟨c,cs,sc⟩ := pad C C₁ small capacity
  obtain ⟨R,first,last,inside,rain,palette,covered⟩ := KotzigSmallColourPaths.cover hn ends c V₁ V₂ C₂ b
    (fun p => replete (c p) (sc (mem_image_of_mem c (mem_univ p))))
    (separate.mono_left sc) robust room
  refine ⟨R,first,last,inside,rain,?_,?_⟩
  · intro d hd
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hd
    rcases mem_union.mp (palette i j) with h|h
    · exact mem_union_left _ (sc h)
    · exact mem_union_right _ h
  · intro d hd
    obtain ⟨⟨i,a⟩,_,eq⟩ := mem_image.mp (cs hd)
    obtain ⟨j,h⟩ := covered i a
    exact mem_image.mpr ⟨(i,j),mem_univ _,h.trans eq⟩

end KotzigSmallColourCover
