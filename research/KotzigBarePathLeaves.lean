import research.KotzigBarePathEndpoints

/-! # Leaf status and leaf neighbours survive bare-path shortcuts -/
namespace KotzigBarePathLeaves
open Finset SimpleGraph KotzigWalkBlocks KotzigBarePathCore KotzigBarePathShortcut
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A} [DecidableRel G.Adj]
  {k m : ℕ}

theorem leaf_core (F : Blocks G (k+1) m) (two : ∀ z, G.degree (F.v z)=2)
    (x : A) (leaf : G.degree x=1) : x ∈ core F := by
  by_contra h
  obtain ⟨i,j,_,_,rfl⟩ := removed F x h
  have := two (i,j)
  omega

theorem leaf_off (F : Blocks G (k+1) m) (two : ∀ z, G.degree (F.v z)=2)
    (x : core F) (leaf : G.degree x.val=1) : ∀ i, x ≠ left F i ∧ x ≠ right F i := by
  intro i
  constructor
  · intro eq
    subst x
    have h := two (i,0)
    change G.degree (F.v (i,0))=1 at leaf
    omega
  · intro eq
    subst x
    have h := two (i,Fin.last k)
    change G.degree (F.v (i,Fin.last k))=1 at leaf
    omega

open Classical in
theorem leaf_iff (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree) (x : core F) :
    (graph F (by omega)).degree x=1 ↔ G.degree x.val=1 := by
  by_cases off : ∀ i, x ≠ left F i ∧ x ≠ right F i
  · rw [KotzigBarePathDegrees.off_degree F (by omega) two x off]
  · push Not at off
    obtain ⟨i,h⟩ := off
    by_cases eq : x=left F i
    · subst x
      have low := KotzigBarePathEndpoints.left_lower F large two original i
      have old := two (i,0)
      change G.degree (left F i).val=2 at old
      omega
    · have eq := h eq
      subst x
      have low := KotzigBarePathEndpoints.right_lower F large two original i
      have old := two (i,Fin.last k)
      change G.degree (right F i).val=2 at old
      omega

theorem leaf_adj (F : Blocks G (k+1) m) (k0 : 0 < k)
    (two : ∀ z, G.degree (F.v z)=2) (x y : core F) (leaf : G.degree y.val=1) :
    (graph F k0).Adj x y ↔ G.Adj x.val y.val := by
  constructor
  · rintro (adj|⟨i,⟨_,eq⟩|⟨_,eq⟩⟩)
    · exact adj
    · exact ((leaf_off F two y leaf i).2 eq).elim
    · exact ((leaf_off F two y leaf i).1 eq).elim
  · exact Or.inl

open Classical in
theorem leaf_neighbors (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree) (x : core F) :
    (univ.filter (fun y => (graph F (by omega)).Adj x y ∧ (graph F (by omega)).degree y=1)).card =
    (univ.filter (fun y => G.Adj x.val y ∧ G.degree y=1)).card := by
  let L := univ.filter (fun y => (graph F (by omega)).Adj x y ∧ (graph F (by omega)).degree y=1)
  have eq : L.image Subtype.val=univ.filter (fun y => G.Adj x.val y ∧ G.degree y=1) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      have hz' := (mem_filter.mp hz).2
      have leaf := (leaf_iff F large two original z).mp hz'.2
      exact mem_filter.mpr ⟨mem_univ _,(leaf_adj F (by omega) two x z leaf).mp hz'.1,leaf⟩
    · intro hy
      have hy' := (mem_filter.mp hy).2
      let z : core F := ⟨y,leaf_core F two y hy'.2⟩
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,
        (leaf_adj F (by omega) two x z hy'.2).mpr hy'.1,
        (leaf_iff F large two original z).mpr hy'.2⟩,rfl⟩
  have size := card_image_of_injective L (Subtype.val_injective : Function.Injective (Subtype.val : core F → A))
  rw [eq] at size
  exact size.symm

end KotzigBarePathLeaves
