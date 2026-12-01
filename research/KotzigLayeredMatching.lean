import research.KotzigLayeredSelection
import research.KotzigMatchingOverlap

/-! # Simultaneous tracks through overlapping near-perfect matchings -/
namespace KotzigLayeredMatching
open Finset

theorem tracks {J V : Type*} [Fintype J] [DecidableEq J] [DecidableEq V] {l m δ : ℕ}
    (S T : Fin l → Finset J) (W : Fin l → Finset V)
    (f : ∀ j, S j ↪ V) (g : ∀ j, T j ↪ V)
    (sf : ∀ j x, f j x ∈ W j) (sg : ∀ j x, g j x ∈ W j)
    (small : ∀ j, (W j).card ≤ Fintype.card J+δ)
    (sl : ∀ j, Fintype.card J ≤ (S j).card+δ)
    (tl : ∀ j, Fintype.card J ≤ (T j).card+δ)
    (apart : Pairwise (fun j k => Disjoint (W j) (W k)))
    (room : m+l*(3*δ) ≤ Fintype.card J) :
    ∃ (a : Fin (l+1) → Fin m ↪ J) (z : (Fin m × Fin l) ↪ V),
      ∀ i j, ∃ (s : S j) (t : T j), a j.castSucc i=s ∧ a j.succ i=t ∧
        z (i,j)=f j s ∧ z (i,j)=g j t := by
  classical
  have overlaps (j) := KotzigMatchingOverlap.overlap (S j) (T j) (W j) (f j) (g j) δ
    (sf j) (sg j) (small j) (sl j) (tl j)
  choose A step bound agree using overlaps
  obtain ⟨start,route,_,next,good⟩ := KotzigLayeredSelection.select step A bound room
  let a (j : Fin (l+1)) : Fin m ↪ J := start.trans (route j).toEmbedding
  have pairs (i : Fin m) (j : Fin l) :
      ∃ (s : S j) (t : T j), a j.castSucc i=s ∧ a j.succ i=t ∧ f j s=g j t := by
    obtain ⟨s,t,hs,ht,eq⟩ := agree j _ (good i j)
    exact ⟨s,t,hs,(next j (start i)).trans ht,eq⟩
  choose left right at_left at_right same using pairs
  let z (p : Fin m × Fin l) := f p.2 (left p.1 p.2)
  have inj : Function.Injective z := by
    rintro ⟨i,j⟩ ⟨k,h⟩ eq
    dsimp only [z] at eq
    by_cases jh : j=h
    · subst h
      have e := (f j).injective eq
      have ik : i=k := (a j.castSucc).injective
        ((at_left i j).trans ((congrArg Subtype.val e).trans (at_left k j).symm))
      exact Prod.ext ik rfl
    · exact (disjoint_left.mp (apart jh) (sf j _) (eq.symm ▸ sf h _)).elim
  refine ⟨a,⟨z,inj⟩,fun i j => ⟨left i j,right i j,at_left i j,at_right i j,rfl,?_⟩⟩
  exact same i j

end KotzigLayeredMatching
