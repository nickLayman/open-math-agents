import research.KotzigBarePathLeaves
import research.KotzigStarRemainder

/-! # Exact loss in the retained star core under bare-path shortcuts -/
namespace KotzigBarePathRetained
open Classical
open Finset SimpleGraph KotzigWalkBlocks KotzigBarePathCore KotzigBarePathShortcut
  KotzigBarePathLeaves KotzigStarRemainder
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A}
  {k m : ℕ}

theorem retained_iff (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree) (d : ℕ) (x : core F) :
    x ∈ retained (graph F (by omega)) d ↔ x.val ∈ retained G d := by
  classical
  simp only [retained,mem_filter,mem_univ,true_and]
  apply not_congr
  constructor
  · rintro ⟨leaf,v,adj,high⟩
    have old := (leaf_iff F large two original x).mp leaf
    refine ⟨old,v.val,(leaf_adj F (by omega) two v x old).mp adj,?_⟩
    rwa [leaf_neighbors F large two original v] at high
  · rintro ⟨leaf,v,adj,high⟩
    have vc : v ∈ core F := KotzigBarePathDegrees.neighbor_core F two x (leaf_off F two x leaf) v adj.symm
    let v' : core F := ⟨v,vc⟩
    refine ⟨(leaf_iff F large two original x).mpr leaf,v',
      (leaf_adj F (by omega) two v' x leaf).mpr adj,?_⟩
    rwa [leaf_neighbors F large two original v']

theorem interior_retained (F : Blocks G (k+1) m) (two : ∀ z, G.degree (F.v z)=2)
    (d : ℕ) : interior F ⊆ retained G d := by
  classical
  intro x hx
  obtain ⟨i,j,_,_,rfl⟩ := (mem_interior F x).mp hx
  have deg := two (i,j)
  simp only [retained,mem_filter,mem_univ,true_and,deg]
  omega

theorem retained_card (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree) (d : ℕ) :
    (retained (graph F (by omega)) d).card+m*(k-1)=(retained G d).card := by
  classical
  have image : (retained (graph F (by omega)) d).image Subtype.val=retained G d \ interior F := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨(retained_iff F large two original d y).mp hy,
        (mem_sdiff.mp y.property).2⟩
    · intro hx
      have h := mem_sdiff.mp hx
      let y : core F := ⟨x,mem_sdiff.mpr ⟨mem_univ _,h.2⟩⟩
      exact mem_image.mpr ⟨y,(retained_iff F large two original d y).mpr h.1,rfl⟩
  have size := card_image_of_injective (retained (graph F (by omega)) d)
    (Subtype.val_injective : Function.Injective (Subtype.val : core F → A))
  rw [image] at size
  have count := card_sdiff_add_card_eq_card (interior_retained F two d)
  rw [size,interior_card F] at count
  exact count

end KotzigBarePathRetained
