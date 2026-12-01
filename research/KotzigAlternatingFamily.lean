import research.KotzigAlternatingPaths

/-! # Simultaneous assembly of alternating connectors and prescribed edges -/
namespace KotzigAlternatingFamily
open Finset KotzigAlternatingPaths

theorem assemble {I V K : Type*} [Fintype I] [DecidableEq V] [DecidableEq K] {r : ℕ}
    (c : V → V → K) (e : ((I × Fin (r+1)) × Fin 4) ↪ V)
    (internal : Function.Injective (fun p : (I × Fin (r+1)) × Fin 3 =>
      c (e (p.1,p.2.castSucc)) (e (p.1,p.2.succ))))
    (links : Function.Injective (fun p : I × Fin r => c (e ((p.1,p.2.castSucc),3)) (e ((p.1,p.2.succ),0))))
    (separate : ∀ i j (s : Fin 3) k (l : Fin r),
      c (e ((i,j),s.castSucc)) (e ((i,j),s.succ)) ≠ c (e ((k,l.castSucc),3)) (e ((k,l.succ),0))) :
    ∃ R : (I × Fin (4*r+4)) ↪ V,
      (∀ i, R (i,0)=e ((i,0),0)) ∧
      (∀ i, R (i,Fin.last (4*r+3))=e ((i,Fin.last r),3)) ∧
      (∀ i j, ∃ a s, R (i,j)=e ((i,a),s)) ∧
      Function.Injective (fun p : I × Fin (4*r+3) => c (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) ∧
      (∀ i (j : Fin (4*r+3)),
        (∃ (a : Fin (r+1)) (s : Fin 3), c (R (i,j.castSucc)) (R (i,j.succ))=c (e ((i,a),s.castSucc)) (e ((i,a),s.succ))) ∨
        ∃ a : Fin r, c (R (i,j.castSucc)) (R (i,j.succ))=c (e ((i,a.castSucc),3)) (e ((i,a.succ),0))) ∧
      ∀ i (a : Fin r), ∃ j : Fin (4*r+3),
        c (R (i,j.castSucc)) (R (i,j.succ))=c (e ((i,a.castSucc),3)) (e ((i,a.succ),0)) := by
  classical
  let segment (i : I) : (Fin (r+1) × Fin 4) ↪ V := ⟨fun p => e ((i,p.1),p.2),by
    intro p q eq
    have h := e.injective eq
    exact congrArg (fun p => (p.1.2,p.2)) h⟩
  let R (p : I × Fin (4*r+4)) := flatten (segment p.1) p.2
  have inj : Function.Injective R := by
    rintro ⟨i,s⟩ ⟨j,t⟩ eq
    have h := e.injective eq
    have ij := congrArg (fun p => p.1.1) h
    have d := congrArg (fun p => p.1.2.val) h
    have m := congrArg (fun p => p.2.val) h
    dsimp [segment] at ij d m
    apply Prod.ext
    · exact ij
    · apply Fin.ext; dsimp; omega
  have inner (i : I) (a : Fin (r+1)) (s : Fin 3) :
      c (R (i,(innerIndex a s).castSucc)) (R (i,(innerIndex a s).succ))=
        c (e ((i,a),s.castSucc)) (e ((i,a),s.succ)) := KotzigAlternatingPaths.inner c (segment i) a s
  have bridge (i : I) (a : Fin r) :
      c (R (i,(bridgeIndex a).castSucc)) (R (i,(bridgeIndex a).succ))=
        c (e ((i,a.castSucc),3)) (e ((i,a.succ),0)) := KotzigAlternatingPaths.bridge c (segment i) a
  refine ⟨⟨R,inj⟩,fun i => at_index (segment i) 0 0,
    fun i => at_index (segment i) (Fin.last r) 3,?_,?_,?_,?_⟩
  · intro i j
    exact ⟨⟨j.val/4,by omega⟩,⟨j.val%4,by omega⟩,rfl⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ eq
    dsimp only at eq
    change c (R (i,j.castSucc)) (R (i,j.succ))=c (R (k,l.castSucc)) (R (k,l.succ)) at eq
    rcases edge_cases j with ⟨a,s,rfl⟩|⟨a,rfl⟩ <;>
      rcases edge_cases l with ⟨b,t,rfl⟩|⟨b,rfl⟩
    · rw [inner,inner] at eq
      have h := @internal ((i,a),s) ((k,b),t) eq
      exact congrArg (fun p : (I × Fin (r+1)) × Fin 3 => (p.1.1,innerIndex p.1.2 p.2)) h
    · rw [inner,bridge] at eq
      exact (separate i a s k b eq).elim
    · rw [bridge,inner] at eq
      exact (separate k b t i a eq.symm).elim
    · rw [bridge,bridge] at eq
      have h := @links (i,a) (k,b) eq
      exact congrArg (fun p : I × Fin r => (p.1,bridgeIndex p.2)) h
  · intro i j
    rcases edge_cases j with ⟨a,s,rfl⟩|⟨a,rfl⟩
    · exact Or.inl ⟨a,s,inner i a s⟩
    · exact Or.inr ⟨a,bridge i a⟩
  · intro i a
    exact ⟨bridgeIndex a,bridge i a⟩

end KotzigAlternatingFamily
