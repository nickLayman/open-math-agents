import research.KotzigShortPathTuples

/-! # Simultaneous short connectors with an indexed vertex array -/
namespace KotzigConnectedTuples
open Finset KotzigShortPathPack KotzigShortPathTuples KotzigRandomSwitcher

theorem connect {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 0 < n) (ends : (I × Fin 2) ↪ Fin (2*n+1))
    (C : Finset (Fin n)) (V : Finset (Fin (2*n+1))) (b : ℕ)
    (robust : KotzigShortConnections.Robust hn (C.disjSum V) b)
    (room : 7*Fintype.card I ≤ b) :
    ∃ e : (I × Fin 4) ↪ Fin (2*n+1),
      (∀ i, e (i,0)=ends (i,0)) ∧ (∀ i, e (i,3)=ends (i,1)) ∧
      (∀ i j, e (i,j)=ends (i,0) ∨ e (i,j)=ends (i,1) ∨ e (i,j) ∈ V) ∧
      Function.Injective (fun p : I × Fin 3 => nd n hn (e (p.1,p.2.castSucc)) (e (p.1,p.2.succ))) ∧
      ∀ i (j : Fin 3), nd n hn (e (i,j.castSucc)) (e (i,j.succ)) ∈ C := by
  classical
  let ix := Fintype.equivFin I
  let u (j : Fin (Fintype.card I)) := ends (ix.symm j,0)
  let v (j : Fin (Fintype.card I)) := ends (ix.symm j,1)
  obtain ⟨f,ok,apart⟩ := KotzigShortConnections.connect hn (C.disjSum V) b
    (Fintype.card I) robust room u v (fun j eq => by
      have h := congrArg (fun p => p.2.val) (ends.injective eq)
      simp at h)
  let P (i : I) := f (ix i)
  have first (i) : (P i).u=ends (i,0) := by simpa [P,u] using (ok (ix i)).1
  have last (i) : (P i).v=ends (i,1) := by simpa [P,v] using (ok (ix i)).2.1
  have valid (i) : Valid hn (P i) := (ok (ix i)).2.2.1
  have inside (i) : block hn (P i) ⊆ C.disjSum V := (ok (ix i)).2.2.2.1
  have fresh (i) : Disjoint (KotzigShortPathPack.inner (P i)) (univ.image ends) := by
    apply ((ok (ix i)).2.2.2.2).mono_right
    intro x hx
    obtain ⟨⟨j,s⟩,_,rfl⟩ := mem_image.mp hx
    fin_cases s
    · apply mem_union_left
      exact mem_image.mpr ⟨ix j,mem_univ _,by simp [u]⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨ix j,mem_univ _,by simp [v]⟩
  have sep : Pairwise (fun i j => Disjoint (block hn (P i)) (block hn (P j))) :=
    fun _ _ ne => apart (fun h => ne (ix.injective h))
  obtain ⟨e,at_e⟩ := embedding hn ends P first last valid fresh sep
  refine ⟨e,?_,?_,?_,?_,?_⟩
  · intro i
    rw [at_e]
    exact first i
  · intro i
    rw [at_e]
    exact last i
  · intro i j
    rw [at_e]
    have h := support (P i) j
    rcases mem_union.mp h with h|h
    · rcases mem_insert.mp h with h|h
      · exact Or.inl (h.trans (first i))
      · exact Or.inr (Or.inl ((mem_singleton.mp h).trans (last i)))
    · exact Or.inr (Or.inr (inr_mem_disjSum.mp (inside i (inr_mem_disjSum.mpr h))))
  · simpa only [at_e] using collective_rainbow hn P valid sep
  · intro i j
    rw [at_e,at_e]
    exact inl_mem_disjSum.mp (inside i (inl_mem_disjSum.mpr (colour_mem hn (P i) j)))

end KotzigConnectedTuples
