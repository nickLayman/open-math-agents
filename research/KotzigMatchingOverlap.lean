import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! # Pair two almost-complete matchings through their common target layer -/
namespace KotzigMatchingOverlap
open Finset

theorem overlap {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (S T : Finset I) (W : Finset V) (f : S ↪ V) (g : T ↪ V) (δ : ℕ)
    (sf : ∀ x, f x ∈ W) (sg : ∀ x, g x ∈ W)
    (small : W.card ≤ Fintype.card I+δ)
    (sl : Fintype.card I ≤ S.card+δ) (tl : Fintype.card I ≤ T.card+δ) :
    ∃ (A : Finset I) (step : Equiv.Perm I), Fintype.card I ≤ A.card+3*δ ∧
      ∀ x ∈ A, ∃ (s : S) (t : T), x=s ∧ step x=t ∧ f s=g t := by
  classical
  let F := univ.image f
  let G := univ.image g
  let Q := F ∩ G
  have fc : F.card=S.card := by simp [F,card_image_of_injective _ f.injective]
  have gc : G.card=T.card := by simp [G,card_image_of_injective _ g.injective]
  have union : F ∪ G ⊆ W := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      exact sf s
    · obtain ⟨t,_,rfl⟩ := mem_image.mp hx
      exact sg t
  have qc : Fintype.card I ≤ Q.card+3*δ := by
    have eq := card_union_add_card_inter F G
    have bound := card_le_card union
    dsimp [Q]
    omega
  have fp (x : Q) : ∃ s : S, f s=x := by
    obtain ⟨s,_,h⟩ := mem_image.mp (mem_inter.mp x.property).1
    exact ⟨s,h⟩
  have gp (x : Q) : ∃ t : T, g t=x := by
    obtain ⟨t,_,h⟩ := mem_image.mp (mem_inter.mp x.property).2
    exact ⟨t,h⟩
  choose a fa using fp
  choose b gb using gp
  let left : Q ↪ I := ⟨fun x => a x,by
    intro x y eq
    apply Subtype.ext
    have h : a x=a y := Subtype.ext eq
    exact (fa x).symm.trans ((congrArg f h).trans (fa y))⟩
  let right : Q ↪ I := ⟨fun x => b x,by
    intro x y eq
    apply Subtype.ext
    have h : b x=b y := Subtype.ext eq
    exact (gb x).symm.trans ((congrArg g h).trans (gb y))⟩
  obtain ⟨step,agree⟩ := Equiv.Perm.exists_extending_pair left right left.injective right.injective
  refine ⟨univ.image left,step,?_,?_⟩
  · simpa only [card_image_of_injective _ left.injective,card_univ,Fintype.card_coe] using qc
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact ⟨a z,b z,rfl,agree z,(fa z).trans (gb z).symm⟩

end KotzigMatchingOverlap
