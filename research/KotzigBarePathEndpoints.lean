import research.KotzigBarePathDegrees

/-! # Shortcut endpoints remain nonleaves -/
namespace KotzigBarePathEndpoints
open Finset SimpleGraph KotzigWalkBlocks KotzigBarePathCore KotzigBarePathShortcut
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A} [DecidableRel G.Adj]
  {k m : ℕ}

theorem left_internal (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (i : Fin m) (y : A)
    (adj : G.Adj (left F i).val y) (outside : y ∉ core F) :
    y=F.v (i,⟨1,by omega⟩) := by
  obtain ⟨j,t,t0,tk,rfl⟩ := removed F y outside
  rcases boundary F two j t t0 tk (left F i).val (left F i).property adj.symm with ⟨tv,eq⟩|⟨_,eq⟩
  · have same := F.v.injective eq
    have ij := congrArg (fun z : Fin m × Fin (k+1) => z.1) same
    dsimp only at ij
    subst j
    exact congrArg (fun z => F.v (i,z)) (Fin.ext tv)
  · have same := F.v.injective eq
    have bad := congrArg (fun z : Fin m × Fin (k+1) => z.2.val) same
    dsimp only [Fin.val_zero,Fin.val_last] at bad
    omega

theorem right_internal (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (i : Fin m) (y : A)
    (adj : G.Adj (right F i).val y) (outside : y ∉ core F) :
    y=F.v (i,⟨k-1,by omega⟩) := by
  obtain ⟨j,t,t0,tk,rfl⟩ := removed F y outside
  rcases boundary F two j t t0 tk (right F i).val (right F i).property adj.symm with ⟨_,eq⟩|⟨tv,eq⟩
  · have same := F.v.injective eq
    have bad := congrArg (fun z : Fin m × Fin (k+1) => z.2.val) same
    dsimp only [Fin.val_zero,Fin.val_last] at bad
    omega
  · have same := F.v.injective eq
    have ij := congrArg (fun z : Fin m × Fin (k+1) => z.1) same
    dsimp only at ij
    subst j
    exact congrArg (fun z => F.v (i,z)) (Fin.ext (by dsimp; omega))

open Classical in
theorem degree_lower (F : Blocks G (k+1) m) (k0 : 0 < k) (x y : core F) (v : A)
    (degree : G.degree x.val=2) (edge : (graph F k0).Adj x y)
    (absent : ¬G.Adj x.val y.val)
    (internal : ∀ z, G.Adj x.val z → z ∉ core F → z=v) :
    2 ≤ (graph F k0).degree x := by
  obtain ⟨z,hz,ne⟩ := exists_mem_ne (s:=G.neighborFinset x.val)
    (by rw [card_neighborFinset_eq_degree,degree]; omega) v
  have adj : G.Adj x.val z := by simpa using hz
  have zc : z ∈ core F := by by_contra h; exact ne (internal z adj h)
  let z' : core F := ⟨z,zc⟩
  have distinct : z' ≠ y := by
    intro eq
    exact absent (congrArg Subtype.val eq ▸ adj)
  have sub : {z',y} ⊆ (graph F k0).neighborFinset x := by
    apply insert_subset_iff.mpr
    exact ⟨((graph F k0).mem_neighborFinset x z').mpr (.inl adj),
      singleton_subset_iff.mpr (((graph F k0).mem_neighborFinset x y).mpr edge)⟩
  have count := card_le_card sub
  have notmem : z' ∉ ({y} : Finset (core F)) := by simpa only [mem_singleton] using distinct
  simpa only [card_insert_of_notMem notmem,card_singleton,
    card_neighborFinset_eq_degree] using count

open Classical in
theorem left_lower (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree) (i : Fin m) :
    2 ≤ (graph F (by omega)).degree (left F i) :=
  degree_lower F (by omega) (left F i) (right F i) (F.v (i,⟨1,by omega⟩))
    (two (i,0)) (.inr ⟨i,.inl ⟨rfl,rfl⟩⟩)
    (KotzigBarePathDegrees.no_chord F large two original i) (left_internal F large two i)

open Classical in
theorem right_lower (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree) (i : Fin m) :
    2 ≤ (graph F (by omega)).degree (right F i) :=
  degree_lower F (by omega) (right F i) (left F i) (F.v (i,⟨k-1,by omega⟩))
    (two (i,Fin.last k)) (.inr ⟨i,.inr ⟨rfl,rfl⟩⟩)
    (fun h => KotzigBarePathDegrees.no_chord F large two original i h.symm) (right_internal F large two i)

end KotzigBarePathEndpoints
