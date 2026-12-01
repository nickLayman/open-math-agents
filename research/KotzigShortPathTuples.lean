import research.KotzigShortConnections

/-! # Convert packed three-edge connectors to indexed simple rainbow paths -/
namespace KotzigShortPathTuples
open Finset KotzigShortPathPack KotzigRandomSwitcher

def path {n : ℕ} (P : Path₃ n) : Fin 4 → Fin (2*n+1) := ![P.u,P.x,P.y,P.v]

theorem injective {n : ℕ} (hn : 0 < n) (P : Path₃ n) (valid : Valid hn P) :
    Function.Injective (path P) := by
  have h := valid.distinct
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,
    and_true,not_or] at h
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all [path]

theorem rainbow {n : ℕ} (hn : 0 < n) (P : Path₃ n) (valid : Valid hn P) :
    Function.Injective (fun j : Fin 3 => nd n hn (path P j.castSucc) (path P j.succ)) := by
  have h := valid.rainbow
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,
    and_true,not_or] at h
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all [path]

theorem support {n : ℕ} (P : Path₃ n) (j : Fin 4) : path P j ∈ {P.u,P.v} ∪ inner P := by
  fin_cases j <;> simp [path,KotzigShortPathPack.inner]

theorem colour_mem {n : ℕ} (hn : 0 < n) (P : Path₃ n) (j : Fin 3) :
    nd n hn (path P j.castSucc) (path P j.succ) ∈ palette hn P := by
  fin_cases j <;> simp [path,palette]

theorem embedding {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 0 < n) (ends : (I × Fin 2) ↪ Fin (2*n+1)) (P : I → Path₃ n)
    (first : ∀ i, (P i).u=ends (i,0)) (last : ∀ i, (P i).v=ends (i,1))
    (valid : ∀ i, Valid hn (P i)) (fresh : ∀ i, Disjoint (inner (P i)) (univ.image ends))
    (apart : Pairwise (fun i j => Disjoint (block hn (P i)) (block hn (P j)))) :
    ∃ e : (I × Fin 4) ↪ Fin (2*n+1), ∀ i j, e (i,j)=path (P i) j := by
  classical
  have localSep : Pairwise (fun i j => Disjoint ({(P i).u,(P i).v} ∪ inner (P i))
      ({(P j).u,(P j).v} ∪ inner (P j))) := by
    have endSub (i) : {(P i).u,(P i).v} ⊆ univ.image ends := by
      intro x hx
      rcases mem_insert.mp hx with h|h
      · rw [h,first]; exact mem_image_of_mem ends (mem_univ (i,0))
      · rw [mem_singleton.mp h,last]; exact mem_image_of_mem ends (mem_univ (i,1))
    intro i j ne
    have ee : Disjoint ({(P i).u,(P i).v} : Finset (Fin (2*n+1))) {(P j).u,(P j).v} := by
      apply disjoint_left.mpr
      intro x hi hj
      simp only [mem_insert,mem_singleton,first,last] at hi hj
      rcases hi with hi|hi <;> rcases hj with hj|hj <;>
        exact ne (congrArg Prod.fst (ends.injective (hi.symm.trans hj)))
    have vv : Disjoint (inner (P i)) (inner (P j)) := by
      apply disjoint_left.mpr
      intro x hi hj
      exact disjoint_left.mp (apart ne) (inr_mem_disjSum.mpr hi) (inr_mem_disjSum.mpr hj)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ee,
      ((fresh j).mono_right (endSub i)).symm⟩,
      disjoint_union_right.mpr ⟨(fresh i).mono_right (endSub j),vv⟩⟩
  refine ⟨⟨fun p => path (P p.1) p.2,?_⟩,fun _ _ => rfl⟩
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  dsimp only at eq
  by_cases ij : i=j
  · subst j
    exact congrArg (fun s => (i,s)) (injective hn (P i) (valid i) eq)
  · exact (disjoint_left.mp (localSep ij) (support (P i) s) (eq.symm ▸ support (P j) t)).elim

theorem collective_rainbow {n : ℕ} {I : Type*} (hn : 0 < n) (P : I → Path₃ n)
    (valid : ∀ i, Valid hn (P i))
    (apart : Pairwise (fun i j => Disjoint (block hn (P i)) (block hn (P j)))) :
    Function.Injective (fun p : I × Fin 3 => nd n hn (path (P p.1) p.2.castSucc) (path (P p.1) p.2.succ)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  dsimp only at eq
  by_cases ij : i=j
  · subst j
    exact congrArg (fun s => (i,s)) (rainbow hn (P i) (valid i) eq)
  · have hi : Sum.inl (nd n hn (path (P i) s.castSucc) (path (P i) s.succ)) ∈ block hn (P i) :=
      inl_mem_disjSum.mpr (colour_mem hn (P i) s)
    have hj : Sum.inl (nd n hn (path (P j) t.castSucc) (path (P j) t.succ)) ∈ block hn (P j) :=
      inl_mem_disjSum.mpr (colour_mem hn (P j) t)
    exact (disjoint_left.mp (apart ij) hi (eq.symm ▸ hj)).elim

end KotzigShortPathTuples
