import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! # Surviving chains through a sequence of almost-complete matchings -/
namespace KotzigLayeredSelection
open Finset

theorem select {I : Type*} [Fintype I] [DecidableEq I] {l m δ : ℕ}
    (step : Fin l → Equiv.Perm I) (S : Fin l → Finset I)
    (loss : ∀ j, Fintype.card I ≤ (S j).card+δ)
    (room : m+l*δ ≤ Fintype.card I) :
    ∃ (start : Fin m ↪ I) (route : Fin (l+1) → Equiv.Perm I),
      route 0=Equiv.refl I ∧
      (∀ j : Fin l, ∀ x, route j.succ x=step j (route j.castSucc x)) ∧
      ∀ a j, route j.castSucc (start a) ∈ S j := by
  classical
  let route : Fin (l+1) → Equiv.Perm I :=
    Fin.induction (Equiv.refl I) (fun j prev => prev.trans (step j))
  let bad (j : Fin l) := (univ \ S j).image (route j.castSucc).symm
  have bc (j) : (bad j).card ≤ δ := by
    rw [show (bad j).card=(univ \ S j).card from card_image_of_injective _ (route j.castSucc).symm.injective]
    have h := card_sdiff_add_card_eq_card (subset_univ (S j))
    have := loss j
    simp only [card_univ] at h
    omega
  let B := univ.biUnion bad
  have count : B.card ≤ l*δ := by
    simpa [B] using card_biUnion_le_card_mul (univ : Finset (Fin l)) bad δ (fun j _ => bc j)
  have cap : m ≤ Fintype.card (univ \ B : Finset I) := by
    have h := card_sdiff_add_card_eq_card (subset_univ B)
    simp only [card_univ] at h
    simp only [Fintype.card_coe]
    omega
  obtain ⟨f⟩ : Nonempty (Fin m ↪ (univ \ B : Finset I)) := Function.Embedding.nonempty_of_card_le (by simpa using cap)
  let start : Fin m ↪ I := f.trans (Function.Embedding.subtype _)
  refine ⟨start,route,rfl,?_,?_⟩
  · intro j x
    simp [route]
  · intro a j
    by_contra no
    apply (mem_sdiff.mp (f a).property).2
    change start a ∈ univ.biUnion bad
    apply mem_biUnion.mpr ⟨j,mem_univ _,?_⟩
    exact mem_image.mpr ⟨route j.castSucc (start a),mem_sdiff.mpr ⟨mem_univ _,no⟩,
      (route j.castSucc).symm_apply_apply _⟩

end KotzigLayeredSelection
