import research.KotzigPathFamilyAppend
import research.KotzigConnectorTerminals
import research.KotzigConnectedTuples

/-! # Attach three-edge connectors at both ends of a rainbow core family -/
namespace KotzigPathEndConnections
open Finset KotzigRandomSwitcher

theorem attach {n k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 0 < n) (k0 : 0 < k) (ends : (I × Fin 2) ↪ Fin (2*n+1))
    (Q : (I × Fin (k+1)) ↪ Fin (2*n+1))
    (V W : Finset (Fin (2*n+1))) (C D : Finset (Fin n)) (b : ℕ)
    (inside : ∀ i j, Q (i,j) ∈ V) (fresh : Disjoint V (univ.image ends)) (vw : Disjoint V W)
    (qr : Function.Injective (fun p : I × Fin k => nd n hn (Q (p.1,p.2.castSucc)) (Q (p.1,p.2.succ))))
    (qc : ∀ i (j : Fin k), nd n hn (Q (i,j.castSucc)) (Q (i,j.succ)) ∈ C)
    (cd : Disjoint C D) (robust : KotzigShortConnections.Robust hn (D.disjSum W) b)
    (room : 7*Fintype.card (I × Fin 2) ≤ b) :
    ∃ R : (I × Fin (3+k+3+1)) ↪ Fin (2*n+1),
      (∀ i, R (i,0)=ends (i,0)) ∧ (∀ i, R (i,Fin.last (3+k+3))=ends (i,1)) ∧
      (∀ i (j : Fin (3+k+3+1)), j ≠ 0 → j ≠ Fin.last (3+k+3) → R (i,j) ∈ V ∪ W) ∧
      Function.Injective (fun p : I × Fin (3+k+3) => nd n hn (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) ∧
      ∀ i (j : Fin (3+k+3)), nd n hn (R (i,j.castSucc)) (R (i,j.succ)) ∈ C ∪ D := by
  classical
  let F : ((I × Fin 1) × Fin 2) ↪ Fin (2*n+1) :=
    ⟨fun p => Q (p.1.1, ![0,Fin.last k] p.2),by
      rintro ⟨⟨i,j⟩,s⟩ ⟨⟨h,l⟩,t⟩ eq
      have e := Q.injective eq
      have ih := congrArg Prod.fst e
      have st := congrArg (fun p => p.2.val) e
      dsimp at ih st
      have jl : j=l := Fin.ext (by omega)
      have se : s=t := by
        fin_cases s <;> fin_cases t <;> simp_all
      exact Prod.ext (Prod.ext ih jl) se⟩
  have fp (i j s) : F ((i,j),s) ∈ V := inside i _
  have fe : Disjoint (univ.image F) (univ.image ends) := by
    apply fresh.mono_left
    intro x hx
    obtain ⟨⟨⟨i,j⟩,s⟩,_,rfl⟩ := mem_image.mp hx
    exact fp i j s
  obtain ⟨T,tf,tl,tleft,tright,_⟩ := KotzigConnectorTerminals.arrange ends F V fp fe
  have t00 (i) : T ((i,0),0)=ends (i,0) := tf i
  have t01 (i) : T ((i,0),1)=Q (i,0) := tleft i 0
  have t10 (i) : T ((i,1),0)=Q (i,Fin.last k) := tright i 0
  have t11 (i) : T ((i,1),1)=ends (i,1) := tl i
  obtain ⟨e,ef,el,ec,rain,palette⟩ := KotzigConnectedTuples.connect hn T D W b robust room
  let A : (I × Fin 4) ↪ Fin (2*n+1) := ⟨fun p => e ((p.1,0),p.2),by
    intro p q eq
    exact congrArg (fun p => (p.1.1,p.2)) (e.injective eq)⟩
  let B : (I × Fin 4) ↪ Fin (2*n+1) := ⟨fun p => e ((p.1,1),p.2),by
    intro p q eq
    exact congrArg (fun p => (p.1.1,p.2)) (e.injective eq)⟩
  have af (i) : A (i,0)=ends (i,0) := (ef (i,0)).trans (t00 i)
  have al (i) : A (i,3)=Q (i,0) := (el (i,0)).trans (t01 i)
  have bf (i) : B (i,0)=Q (i,Fin.last k) := (ef (i,1)).trans (t10 i)
  have bl (i) : B (i,3)=ends (i,1) := (el (i,1)).trans (t11 i)
  have ac (i s) : A (i,s)=ends (i,0) ∨ A (i,s)=Q (i,0) ∨ A (i,s) ∈ W := by
    change e ((i,0),s)=ends (i,0) ∨ e ((i,0),s)=Q (i,0) ∨ e ((i,0),s) ∈ W
    simpa only [t00,t01] using ec (i,0) s
  have bc (i s) : B (i,s)=Q (i,Fin.last k) ∨ B (i,s)=ends (i,1) ∨ B (i,s) ∈ W := by
    change e ((i,1),s)=Q (i,Fin.last k) ∨ e ((i,1),s)=ends (i,1) ∨ e ((i,1),s) ∈ W
    simpa only [t10,t11] using ec (i,1) s
  have ar : Function.Injective (fun p : I × Fin 3 => nd n hn (A (p.1,p.2.castSucc)) (A (p.1,p.2.succ))) := by
    intro p q eq
    exact congrArg (fun p => (p.1.1,p.2)) (@rain ((p.1,0),p.2) ((q.1,0),q.2) eq)
  have br : Function.Injective (fun p : I × Fin 3 => nd n hn (B (p.1,p.2.castSucc)) (B (p.1,p.2.succ))) := by
    intro p q eq
    exact congrArg (fun p => (p.1.1,p.2)) (@rain ((p.1,1),p.2) ((q.1,1),q.2) eq)
  have ap (i) (s : Fin 3) : nd n hn (A (i,s.castSucc)) (A (i,s.succ)) ∈ D := palette (i,0) s
  have bp (i) (s : Fin 3) : nd n hn (B (i,s.castSucc)) (B (i,s.succ)) ∈ D := palette (i,1) s
  have aq (i s j t) (eq : A (i,s)=Q (j,t)) : i=j ∧ s=Fin.last 3 := by
    rcases ac i s with h|h|h
    · exact (disjoint_left.mp fresh (inside j t) (eq ▸ h.symm ▸ mem_image_of_mem ends (mem_univ (i,0)))).elim
    · have ij := congrArg Prod.fst (Q.injective (h.symm.trans eq))
      exact ⟨ij,congrArg Prod.snd (A.injective (h.trans (al i).symm))⟩
    · exact (disjoint_left.mp vw (inside j t) (eq ▸ h)).elim
  have qb (i s j t) (eq : Q (i,s)=B (j,t)) : i=j ∧ s=Fin.last k := by
    rcases bc j t with h|h|h
    · have ij := Q.injective (eq.trans h)
      exact ⟨congrArg Prod.fst ij,congrArg Prod.snd ij⟩
    · exact (disjoint_left.mp fresh (inside i s) ((eq.trans h).symm ▸ mem_image_of_mem ends (mem_univ (j,1)))).elim
    · exact (disjoint_left.mp vw (inside i s) (eq.symm ▸ h)).elim
  obtain ⟨P,pf,pl,pc,pr,pcol⟩ := KotzigPathFamilyAppend.append (nd n hn) A Q al aq ar qr
    (fun i s j t eq => disjoint_left.mp cd (qc j t) (eq ▸ ap i s))
  have pb (i s j t) (eq : P (i,s)=B (j,t)) : i=j ∧ s=Fin.last (3+k) := by
    rcases pc i s with ⟨a,h⟩|⟨a,h⟩
    · have bad := congrArg (fun p => p.1.2.val) (e.injective (h.symm.trans eq))
      simp at bad
    · obtain ⟨ij,_⟩ := qb i a j t (h.symm.trans eq)
      subst j
      have endeq : P (i,s)=P (i,Fin.last (3+k)) :=
        h.trans ((congrArg (fun a => Q (i,a)) (qb i a i t (h.symm.trans eq)).2).trans (pl i).symm)
      exact ⟨rfl,congrArg Prod.snd (P.injective endeq)⟩
  have sep (i : I) (s : Fin (3+k)) (j : I) (t : Fin 3) :
      nd n hn (P (i,s.castSucc)) (P (i,s.succ)) ≠ nd n hn (B (j,t.castSucc)) (B (j,t.succ)) := by
    intro eq
    rcases pcol i s with ⟨a,h⟩|⟨a,h⟩
    · have bad := congrArg (fun p => p.1.2.val) (@rain ((i,0),a) ((j,1),t) (h.symm.trans eq))
      simp at bad
    · exact disjoint_left.mp cd (qc i a) ((h.symm.trans eq).symm ▸ bp j t)
  obtain ⟨R,rf,rl,rc,rr,rcol⟩ := KotzigPathFamilyAppend.append (nd n hn) P B
    (fun i => (pl i).trans (bf i).symm) pb pr br sep
  have first (i) : R (i,0)=ends (i,0) := (rf i).trans ((pf i).trans (af i))
  have last (i) : R (i,Fin.last (3+k+3))=ends (i,1) := (rl i).trans (bl i)
  have support (i j) : R (i,j)=ends (i,0) ∨ R (i,j)=ends (i,1) ∨ R (i,j) ∈ V ∪ W := by
    rcases rc i j with ⟨a,h⟩|⟨a,h⟩
    · rcases pc i a with ⟨s,g⟩|⟨s,g⟩
      · rw [h,g]
        rcases ac i s with q|q|q
        · exact Or.inl q
        · exact Or.inr (Or.inr (mem_union_left _ (q.symm ▸ inside i 0)))
        · exact Or.inr (Or.inr (mem_union_right _ q))
      · exact Or.inr (Or.inr (mem_union_left _ ((h.trans g).symm ▸ inside i s)))
    · rw [h]
      rcases bc i a with q|q|q
      · exact Or.inr (Or.inr (mem_union_left _ (q.symm ▸ inside i (Fin.last k))))
      · exact Or.inr (Or.inl q)
      · exact Or.inr (Or.inr (mem_union_right _ q))
  refine ⟨R,first,last,?_,rr,?_⟩
  · intro i j j0 jl
    rcases support i j with h|h|h
    · exact (j0 (congrArg Prod.snd (R.injective (h.trans (first i).symm)))).elim
    · exact (jl (congrArg Prod.snd (R.injective (h.trans (last i).symm)))).elim
    · exact h
  · intro i j
    rcases rcol i j with ⟨a,h⟩|⟨a,h⟩
    · rcases pcol i a with ⟨s,g⟩|⟨s,g⟩
      · exact mem_union_right _ ((h.trans g).symm ▸ ap i s)
      · exact mem_union_left _ ((h.trans g).symm ▸ qc i s)
    · exact mem_union_right _ (h.symm ▸ bp i a)

end KotzigPathEndConnections
