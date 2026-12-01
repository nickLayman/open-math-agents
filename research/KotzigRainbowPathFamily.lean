import research.KotzigPathFamilyUnion

/-! # A checked rainbow path family and its exact palette -/
namespace KotzigRainbowPathFamily
open Finset

structure Family {I V K : Type*} (c : V → V → K) (u v : I → V) (U : Finset V) (k : ℕ) where
  path : (I × Fin (k+1)) ↪ V
  first : ∀ i, path (i,0)=u i
  last : ∀ i, path (i,Fin.last k)=v i
  inside : ∀ i (j : Fin (k+1)), j ≠ 0 → j ≠ Fin.last k → path (i,j) ∈ U
  rainbow : Function.Injective (fun p : I × Fin k => c (path (p.1,p.2.castSucc)) (path (p.1,p.2.succ)))

def Family.palette {I V K : Type*} [Fintype I] [DecidableEq K] {c : V → V → K}
    {u v : I → V} {U : Finset V} {k : ℕ} (P : Family c u v U k) : Finset K :=
  univ.image (fun p : I × Fin k => c (P.path (p.1,p.2.castSucc)) (P.path (p.1,p.2.succ)))

theorem Family.palette_card {I V K : Type*} [Fintype I] [DecidableEq K] {c : V → V → K}
    {u v : I → V} {U : Finset V} {k : ℕ} (P : Family c u v U k) :
    P.palette.card=Fintype.card I*k := by simp [Family.palette,card_image_of_injective _ P.rainbow]

theorem Family.support {I V K : Type*} {c : V → V → K} {u v : I → V} {U : Finset V} {k : ℕ}
    (P : Family c u v U k) (i) (s : Fin (k+1)) : P.path (i,s)=u i ∨ P.path (i,s)=v i ∨ P.path (i,s) ∈ U := by
  by_cases s0 : s=0
  · exact Or.inl (s0.symm ▸ P.first i)
  by_cases sl : s=Fin.last k
  · exact Or.inr (Or.inl (sl.symm ▸ P.last i))
  exact Or.inr (Or.inr (P.inside i s s0 sl))

theorem merge {I J V K : Type*} [Fintype I] [Fintype J] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : V → V → K) (ends : ((I ⊕ J) × Fin 2) ↪ V) (U W : Finset V)
    (P : Family c (fun i => ends (.inl i,0)) (fun i => ends (.inl i,1)) U k)
    (Q : Family c (fun i => ends (.inr i,0)) (fun i => ends (.inr i,1)) W k)
    (uw : Disjoint U W) (fresh : Disjoint (U ∪ W) (univ.image ends))
    (ab : Disjoint P.palette Q.palette) :
    ∃ R : Family c (fun i => ends (i,0)) (fun i => ends (i,1)) (U ∪ W) k,
      R.palette=P.palette ∪ Q.palette := by
  obtain ⟨R,first,last,support,rain,palette⟩ := KotzigPathFamilyUnion.unite c ends P.path Q.path U W P.palette Q.palette
    P.first P.last Q.first Q.last P.support Q.support uw fresh P.rainbow Q.rainbow
    (fun i s => mem_image_of_mem _ (mem_univ (i,s))) (fun i s => mem_image_of_mem _ (mem_univ (i,s))) ab
  have inside (i) (j : Fin (k+1)) (j0 : j ≠ 0) (jl : j ≠ Fin.last k) : R (i,j) ∈ U ∪ W := by
    rcases support i j with h|h|h
    · exact (j0 (congrArg Prod.snd (R.injective (h.trans (first i).symm)))).elim
    · exact (jl (congrArg Prod.snd (R.injective (h.trans (last i).symm)))).elim
    · exact h
  exact ⟨⟨R,first,last,inside,rain⟩,palette⟩

end KotzigRainbowPathFamily
