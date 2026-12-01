import research.KotzigBarePathShortcutTree

/-! # Exact partition of tree edges into core edges and bare-path edges -/
namespace KotzigBarePathEdges
open Finset SimpleGraph KotzigWalkBlocks KotzigBarePathCore KotzigBarePathShortcut
  KotzigBarePathShortcutTree
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A} [DecidableRel G.Adj]
  {k m : ℕ}

theorem core_count (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree) :
    (G.induce (core F : Set A)).edgeFinset.card+m*k=G.edgeFinset.card := by
  classical
  have full := (tree F large two original).card_edgeFinset
  have upper := shortcut_edges F (by omega)
  have lower := core_edges F large
  have vertices := core_card F
  have total := original.card_edgeFinset
  have relation : m*k=m*(k-1)+m := by
    calc
      _ = m*(k-1+1) := congrArg (m*·) (by omega)
      _ = _ := by ring
  simp only [Fintype.card_coe] at full
  omega

theorem partition (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree) :
    G.edgeFinset.filter (fun e => e.toFinset ⊆ core F) ∪ univ.image (edge F)=G.edgeFinset := by
  classical
  have dis : Disjoint (G.edgeFinset.filter (fun e => e.toFinset ⊆ core F)) (univ.image (edge F)) := by
    apply Finset.disjoint_left.mpr
    intro e ho hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    exact edge_not_core F large z (mem_filter.mp ho).2
  apply eq_of_subset_of_card_le
  · apply union_subset (filter_subset _ _)
    intro e he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact edge_mem F z
  · rw [card_union_of_disjoint dis,G.card_filter_edgeFinset_toFinset_subset,
      card_image_of_injective _ (edge_injective F),card_univ,Fintype.card_prod]
    simp only [Fintype.card_fin,core_count F large two original,le_refl]

theorem classify (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree) (x y : A) (adj : G.Adj x y) :
    (x ∈ core F ∧ y ∈ core F) ∨ ∃ (i : Fin m) (j : Fin k),
      (x=F.v (i,j.castSucc) ∧ y=F.v (i,j.succ)) ∨
      (x=F.v (i,j.succ) ∧ y=F.v (i,j.castSucc)) := by
  classical
  have mem : s(x,y) ∈ G.edgeFinset := by simpa using adj
  rw [← partition F large two original] at mem
  rcases mem_union.mp mem with old|path
  · have sub := (mem_filter.mp old).2
    exact .inl ⟨sub (by simp),sub (by simp)⟩
  · obtain ⟨⟨i,j⟩,_,eq⟩ := mem_image.mp path
    exact .inr ⟨i,j,Sym2.eq_iff.mp eq.symm⟩

end KotzigBarePathEdges
