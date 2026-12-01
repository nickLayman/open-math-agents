import research.KotzigBarePathShortcutTree

/-! # Degrees away from the shortcut endpoints and absence of old chords -/
namespace KotzigBarePathDegrees
open Finset SimpleGraph KotzigWalkBlocks KotzigBarePathCore KotzigBarePathShortcut
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A} [DecidableRel G.Adj]
  {k m : ℕ}

theorem no_chord (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree) (i : Fin m) :
    ¬G.Adj (left F i).val (right F i).val := by
  classical
  intro chord
  have k0 : 0 < k := by omega
  let old := (G.induce (core F : Set A)).edgeFinset
  let extra := (univ.erase i).image (fun j => s(left F j,right F j))
  have size : extra.card ≤ m-1 := by
    have h := card_image_le (s:=univ.erase i) (f:=fun j => s(left F j,right F j))
    simpa only [extra,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] using h
  have link (j : Fin m) : s(left F j,right F j) ∈ old ∪ extra := by
    by_cases eq : j=i
    · subst j
      exact mem_union_left _ (by simpa [old] using chord)
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_erase.mpr ⟨eq,mem_univ _⟩,rfl⟩)
  have sub : (graph F k0).edgeFinset ⊆ old ∪ extra := by
    intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      have adj : (graph F k0).Adj x y := by simpa using hz
      rcases adj with edge|⟨j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact mem_union_left _ (by simpa [old] using edge)
      · exact link j
      · have eq : s(left F j,right F j)=s(right F j,left F j) := by simp
        exact eq ▸ link j
  have bound : (graph F k0).edgeFinset.card ≤ old.card+(m-1) :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left size _))
  have full := (KotzigBarePathShortcutTree.tree F large two original).card_edgeFinset
  have oldCount := KotzigBarePathShortcutTree.core_edges F large
  have vertices := core_card F
  have total := original.card_edgeFinset
  have relation : m*k=m*(k-1)+m := by
    calc
      _ = m*(k-1+1) := congrArg (m*·) (by omega)
      _ = _ := by ring
  change old.card+m*k ≤ G.edgeFinset.card at oldCount
  simp only [Fintype.card_coe] at full
  have positive : 0 < m := by have h := i.isLt; omega
  omega

theorem neighbor_core (F : Blocks G (k+1) m) (two : ∀ z, G.degree (F.v z)=2)
    (x : core F) (off : ∀ i, x ≠ left F i ∧ x ≠ right F i) (y : A) (adj : G.Adj x.val y) :
    y ∈ core F := by
  by_contra outside
  obtain ⟨i,j,j0,jk,rfl⟩ := removed F y outside
  rcases boundary F two i j j0 jk x.val x.property adj.symm with ⟨_,eq⟩|⟨_,eq⟩
  · exact (off i).1 (Subtype.ext eq)
  · exact (off i).2 (Subtype.ext eq)

open Classical in
theorem off_degree (F : Blocks G (k+1) m) (k0 : 0 < k) (two : ∀ z, G.degree (F.v z)=2)
    (x : core F) (off : ∀ i, x ≠ left F i ∧ x ≠ right F i) :
    (graph F k0).degree x=G.degree x.val := by
  have neighbors : (graph F k0).neighborFinset x=(G.induce (core F : Set A)).neighborFinset x := by
    ext y
    simp only [mem_neighborFinset]
    constructor
    · rintro (adj|⟨i,⟨eq,_⟩|⟨eq,_⟩⟩)
      · exact adj
      · exact ((off i).1 eq).elim
      · exact ((off i).2 eq).elim
    · exact Or.inl
  calc
    _ = (G.induce (core F : Set A)).degree x := congrArg Finset.card neighbors
    _ = G.degree x.val := by
      have sub : G.neighborSet x.val ⊆ (core F : Set A) := fun y hy => neighbor_core F two x off y hy
      convert G.degree_induce_of_neighborSet_subset (s := (core F : Set A)) (v := x) sub using 1
      unfold SimpleGraph.degree
      congr 1
      ext y
      simp only [mem_neighborFinset]

end KotzigBarePathDegrees
