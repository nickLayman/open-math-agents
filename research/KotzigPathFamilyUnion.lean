import Mathlib.Tactic

/-! # Unite path families using disjoint interior and colour reservoirs -/
namespace KotzigPathFamilyUnion
open Finset

theorem unite {I J V K : Type*} [Fintype I] [Fintype J] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : V → V → K) (ends : ((I ⊕ J) × Fin 2) ↪ V)
    (P : (I × Fin (k+1)) ↪ V) (Q : (J × Fin (k+1)) ↪ V)
    (U W : Finset V) (A B : Finset K)
    (pf : ∀ i, P (i,0)=ends (.inl i,0)) (pl : ∀ i, P (i,Fin.last k)=ends (.inl i,1))
    (qf : ∀ i, Q (i,0)=ends (.inr i,0)) (ql : ∀ i, Q (i,Fin.last k)=ends (.inr i,1))
    (ps : ∀ i s, P (i,s)=ends (.inl i,0) ∨ P (i,s)=ends (.inl i,1) ∨ P (i,s) ∈ U)
    (qs : ∀ i s, Q (i,s)=ends (.inr i,0) ∨ Q (i,s)=ends (.inr i,1) ∨ Q (i,s) ∈ W)
    (uw : Disjoint U W) (fresh : Disjoint (U ∪ W) (univ.image ends))
    (pr : Function.Injective (fun p : I × Fin k => c (P (p.1,p.2.castSucc)) (P (p.1,p.2.succ))))
    (qr : Function.Injective (fun p : J × Fin k => c (Q (p.1,p.2.castSucc)) (Q (p.1,p.2.succ))))
    (pc : ∀ i (s : Fin k), c (P (i,s.castSucc)) (P (i,s.succ)) ∈ A)
    (qc : ∀ i (s : Fin k), c (Q (i,s.castSucc)) (Q (i,s.succ)) ∈ B)
    (ab : Disjoint A B) :
    ∃ R : ((I ⊕ J) × Fin (k+1)) ↪ V,
      (∀ i, R (i,0)=ends (i,0)) ∧ (∀ i, R (i,Fin.last k)=ends (i,1)) ∧
      (∀ i s, R (i,s)=ends (i,0) ∨ R (i,s)=ends (i,1) ∨ R (i,s) ∈ U ∪ W) ∧
      Function.Injective (fun p : (I ⊕ J) × Fin k => c (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) ∧
      univ.image (fun p : (I ⊕ J) × Fin k => c (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) =
        univ.image (fun p : I × Fin k => c (P (p.1,p.2.castSucc)) (P (p.1,p.2.succ))) ∪
        univ.image (fun p : J × Fin k => c (Q (p.1,p.2.castSucc)) (Q (p.1,p.2.succ))) := by
  classical
  have end_ne (i : I) (j : J) (s t : Fin 2) : ends (.inl i,s) ≠ ends (.inr j,t) := by
    intro eq
    have bad := congrArg Prod.fst (ends.injective eq)
    cases bad
  have end_u (i : I ⊕ J) (s : Fin 2) : ends (i,s) ∉ U :=
    fun h => disjoint_left.mp fresh (mem_union_left _ h) (mem_image_of_mem _ (mem_univ _))
  have end_w (i : I ⊕ J) (s : Fin 2) : ends (i,s) ∉ W :=
    fun h => disjoint_left.mp fresh (mem_union_right _ h) (mem_image_of_mem _ (mem_univ _))
  have separate (i s j t) : P (i,s) ≠ Q (j,t) := by
    intro eq
    rcases ps i s with h|h|h <;> rcases qs j t with g|g|g
    · exact end_ne i j 0 0 (h.symm.trans (eq.trans g))
    · exact end_ne i j 0 1 (h.symm.trans (eq.trans g))
    · exact end_w (.inl i) 0 ((eq.symm.trans h) ▸ g)
    · exact end_ne i j 1 0 (h.symm.trans (eq.trans g))
    · exact end_ne i j 1 1 (h.symm.trans (eq.trans g))
    · exact end_w (.inl i) 1 ((eq.symm.trans h) ▸ g)
    · exact end_u (.inr j) 0 ((eq.trans g) ▸ h)
    · exact end_u (.inr j) 1 ((eq.trans g) ▸ h)
    · exact disjoint_left.mp uw h (eq.symm ▸ g)
  let R (p : (I ⊕ J) × Fin (k+1)) := p.1.elim (fun i => P (i,p.2)) (fun j => Q (j,p.2))
  have inj : Function.Injective R := by
    rintro ⟨i,s⟩ ⟨j,t⟩ eq
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg (fun p : I × Fin (k+1) => (Sum.inl p.1,p.2)) (P.injective eq)
      | inr j => exact (separate i s j t eq).elim
    | inr i =>
      cases j with
      | inl j => exact (separate j t i s eq.symm).elim
      | inr j => exact congrArg (fun p : J × Fin (k+1) => (Sum.inr p.1,p.2)) (Q.injective eq)
  refine ⟨⟨R,inj⟩,?_,?_,?_,?_,?_⟩
  · intro i; cases i with
    | inl i => exact pf i
    | inr i => exact qf i
  · intro i; cases i with
    | inl i => exact pl i
    | inr i => exact ql i
  · intro i s
    cases i with
    | inl i => exact (ps i s).imp_right (Or.imp_right (mem_union_left _))
    | inr i => exact (qs i s).imp_right (Or.imp_right (mem_union_right _))
  · rintro ⟨i,s⟩ ⟨j,t⟩ eq
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg (fun p : I × Fin k => (Sum.inl p.1,p.2)) (@pr (i,s) (j,t) eq)
      | inr j =>
        change c (P (i,s.castSucc)) (P (i,s.succ))=c (Q (j,t.castSucc)) (Q (j,t.succ)) at eq
        exact (disjoint_left.mp ab (pc i s) (eq.symm ▸ qc j t)).elim
    | inr i =>
      cases j with
      | inl j =>
        change c (Q (i,s.castSucc)) (Q (i,s.succ))=c (P (j,t.castSucc)) (P (j,t.succ)) at eq
        exact (disjoint_left.mp ab (pc j t) (eq ▸ qc i s)).elim
      | inr j => exact congrArg (fun p : J × Fin k => (Sum.inr p.1,p.2)) (@qr (i,s) (j,t) eq)
  · ext d
    constructor
    · intro hd
      obtain ⟨⟨i,s⟩,_,eq⟩ := mem_image.mp hd
      cases i with
      | inl i => exact mem_union_left _ (mem_image.mpr ⟨(i,s),mem_univ _,eq⟩)
      | inr i => exact mem_union_right _ (mem_image.mpr ⟨(i,s),mem_univ _,eq⟩)
    · intro hd
      rcases mem_union.mp hd with h|h
      · obtain ⟨⟨i,s⟩,_,eq⟩ := mem_image.mp h
        exact mem_image.mpr ⟨(.inl i,s),mem_univ _,eq⟩
      · obtain ⟨⟨i,s⟩,_,eq⟩ := mem_image.mp h
        exact mem_image.mpr ⟨(.inr i,s),mem_univ _,eq⟩

end KotzigPathFamilyUnion
