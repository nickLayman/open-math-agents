import research.KotzigPathAppend

/-! # Concatenate two globally disjoint rainbow path families -/
namespace KotzigPathFamilyAppend
open Finset

theorem append {I V K : Type*} [DecidableEq V] {l m : ℕ}
    (c : V → V → K) (P : (I × Fin (l+1)) ↪ V) (Q : (I × Fin (m+1)) ↪ V)
    (joint : ∀ i, P (i,Fin.last l)=Q (i,0))
    (intersect : ∀ i s j t, P (i,s)=Q (j,t) → i=j ∧ s=Fin.last l)
    (pr : Function.Injective (fun p : I × Fin l => c (P (p.1,p.2.castSucc)) (P (p.1,p.2.succ))))
    (qr : Function.Injective (fun p : I × Fin m => c (Q (p.1,p.2.castSucc)) (Q (p.1,p.2.succ))))
    (separate : ∀ i (s : Fin l) j (t : Fin m),
      c (P (i,s.castSucc)) (P (i,s.succ)) ≠ c (Q (j,t.castSucc)) (Q (j,t.succ))) :
    ∃ R : (I × Fin (l+m+1)) ↪ V,
      (∀ i, R (i,0)=P (i,0)) ∧ (∀ i, R (i,Fin.last (l+m))=Q (i,Fin.last m)) ∧
      (∀ i j, (∃ s, R (i,j)=P (i,s)) ∨ ∃ t, R (i,j)=Q (i,t)) ∧
      Function.Injective (fun p : I × Fin (l+m) => c (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) ∧
      ∀ i (j : Fin (l+m)),
        (∃ s : Fin l, c (R (i,j.castSucc)) (R (i,j.succ))=c (P (i,s.castSucc)) (P (i,s.succ))) ∨
        ∃ t : Fin m, c (R (i,j.castSucc)) (R (i,j.succ))=c (Q (i,t.castSucc)) (Q (i,t.succ)) := by
  let R (p : I × Fin (l+m+1)) := KotzigPathAppend.append (fun j => P (p.1,j)) (fun j => Q (p.1,j)) p.2
  have left (i) (j : Fin (l+m+1)) (h : j.val < l) : R (i,j)=P (i,⟨j.val,by omega⟩) :=
    KotzigPathAppend.left _ _ (joint i) ⟨j.val,by omega⟩
  have right (i) (j : Fin (l+m+1)) (h : ¬j.val < l) : R (i,j)=Q (i,⟨j.val-l,by omega⟩) := by
    change KotzigPathAppend.append (fun s => P (i,s)) (fun s => Q (i,s)) j=_
    convert KotzigPathAppend.right (fun s => P (i,s)) (fun s => Q (i,s)) (⟨j.val-l,by omega⟩ : Fin (m+1)) using 1
    congr 1
    apply Fin.ext
    dsimp
    omega
  have inj : Function.Injective R := by
    rintro ⟨i,s⟩ ⟨j,t⟩ eq
    by_cases sl : s.val < l <;> by_cases tl : t.val < l
    · rw [left i s sl,left j t tl] at eq
      have h := P.injective eq
      have ij : i=j := congrArg (fun p => p.1) h
      have st : s=t := Fin.ext (congrArg (fun p => p.2.val) h)
      exact Prod.ext ij st
    · rw [left i s sl,right j t tl] at eq
      have h := congrArg Fin.val (intersect i _ j _ eq).2
      dsimp at h
      omega
    · rw [right i s sl,left j t tl] at eq
      have h := congrArg Fin.val (intersect j _ i _ eq.symm).2
      dsimp at h
      omega
    · rw [right i s sl,right j t tl] at eq
      have h := Q.injective eq
      have v := congrArg (fun p => p.2.val) h
      dsimp at v
      have ij : i=j := congrArg (fun p => p.1) h
      have st : s=t := Fin.ext (by omega)
      exact Prod.ext ij st
  have edge (i) (j : Fin (l+m)) : c (R (i,j.castSucc)) (R (i,j.succ))=
      Fin.append (fun s : Fin l => c (P (i,s.castSucc)) (P (i,s.succ)))
        (fun t : Fin m => c (Q (i,t.castSucc)) (Q (i,t.succ))) j :=
    congrFun (KotzigPathAppend.colours c (fun s => P (i,s)) (fun s => Q (i,s)) (joint i)) j
  refine ⟨⟨R,inj⟩,fun i => (KotzigPathAppend.endpoints (fun s => P (i,s)) (fun s => Q (i,s)) (joint i)).1,
    fun i => (KotzigPathAppend.endpoints (fun s => P (i,s)) (fun s => Q (i,s)) (joint i)).2,?_,?_,?_⟩
  · intro i j
    by_cases h : j.val < l
    · exact Or.inl ⟨_,left i j h⟩
    · exact Or.inr ⟨_,right i j h⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ eq
    change c (R (i,s.castSucc)) (R (i,s.succ))=c (R (j,t.castSucc)) (R (j,t.succ)) at eq
    rw [edge,edge] at eq
    revert eq
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s <;>
      refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;> intro eq
    · simp only [Fin.append_left] at eq
      exact congrArg (fun p : I × Fin l => (p.1,p.2.castAdd m)) (@pr (i,s) (j,t) eq)
    · simp only [Fin.append_left,Fin.append_right] at eq
      exact (separate i s j t eq).elim
    · simp only [Fin.append_left,Fin.append_right] at eq
      exact (separate j t i s eq.symm).elim
    · simp only [Fin.append_right] at eq
      exact congrArg (fun p : I × Fin m => (p.1,p.2.natAdd l)) (@qr (i,s) (j,t) eq)
  · intro i j
    change (∃ s : Fin l, c (R (i,j.castSucc)) (R (i,j.succ))=_) ∨
      ∃ t : Fin m, c (R (i,j.castSucc)) (R (i,j.succ))=_
    rw [edge]
    refine Fin.addCases (fun s => ?_) (fun t => ?_) j
    · exact Or.inl ⟨s,Fin.append_left _ _ s⟩
    · exact Or.inr ⟨t,Fin.append_right _ _ t⟩

end KotzigPathFamilyAppend
