import research.KotzigPrescribedEdges
import research.KotzigConnectorTerminals
import research.KotzigConnectedTuples
import research.KotzigAlternatingFamily

/-! # Finite simultaneous path cover of a prescribed small colour set -/
namespace KotzigSmallColourPaths
open Finset KotzigRandomSwitcher

theorem cover {n r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 0 < n) (ends : (I × Fin 2) ↪ Fin (2*n+1))
    (c : (I × Fin r) ↪ Fin n) (V₁ V₂ : Finset (Fin (2*n+1))) (C₂ : Finset (Fin n)) (b : ℕ)
    (replete : ∀ p, ((univ.image ends).card+2*Fintype.card (I × Fin r))*4 <
      (edges (nd n hn) V₁ V₁ (c p)).card)
    (separate : Disjoint (univ.image c) C₂)
    (robust : KotzigShortConnections.Robust hn (C₂.disjSum V₂) b)
    (room : 7*Fintype.card (I × Fin (r+1)) ≤ b) :
    ∃ R : (I × Fin (4*r+4)) ↪ Fin (2*n+1),
      (∀ i, R (i,0)=ends (i,0)) ∧ (∀ i, R (i,Fin.last (4*r+3))=ends (i,1)) ∧
      (∀ i (j : Fin (4*r+4)), j ≠ 0 → j ≠ Fin.last (4*r+3) → R (i,j) ∈ V₁ ∪ V₂) ∧
      Function.Injective (fun p : I × Fin (4*r+3) => nd n hn (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) ∧
      (∀ i (j : Fin (4*r+3)), nd n hn (R (i,j.castSucc)) (R (i,j.succ)) ∈ univ.image c ∪ C₂) ∧
      ∀ i (a : Fin r), ∃ j : Fin (4*r+3), nd n hn (R (i,j.castSucc)) (R (i,j.succ))=c (i,a) := by
  classical
  obtain ⟨E,inside,shade⟩ := KotzigPrescribedEdges.choose (nd n hn) (nd_symm hn) (nd_two hn)
    c V₁ (univ.image ends) replete
  have fresh : Disjoint (univ.image E) (univ.image ends) := by
    apply disjoint_left.mpr
    intro x hx he
    obtain ⟨⟨i,s⟩,_,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp (inside i s)).2 he
  obtain ⟨T,tf,tl,tleft,tright,tcover⟩ := KotzigConnectorTerminals.arrange ends E V₁
    (fun i j s => (mem_sdiff.mp (inside (i,j) s)).1) fresh
  obtain ⟨e,ef,el,ecover,rain,palette⟩ := KotzigConnectedTuples.connect hn T C₂ V₂ b robust room
  have bridge (i : I) (a : Fin r) :
      nd n hn (e ((i,a.castSucc),3)) (e ((i,a.succ),0))=c (i,a) := by
    rw [el,ef,tleft,tright]
    exact shade (i,a)
  have links : Function.Injective (fun p : I × Fin r =>
      nd n hn (e ((p.1,p.2.castSucc),3)) (e ((p.1,p.2.succ),0))) := by
    intro p q eq
    dsimp only at eq
    rw [bridge,bridge] at eq
    exact c.injective eq
  have sep (i : I) (j : Fin (r+1)) (s : Fin 3) (k : I) (l : Fin r) :
      nd n hn (e ((i,j),s.castSucc)) (e ((i,j),s.succ)) ≠
        nd n hn (e ((k,l.castSucc),3)) (e ((k,l.succ),0)) := by
    rw [bridge]
    intro eq
    exact disjoint_left.mp separate (mem_image_of_mem c (mem_univ (k,l))) (eq ▸ palette (i,j) s)
  obtain ⟨R,rf,rl,vertices,globalRain,colours,covered⟩ := KotzigAlternatingFamily.assemble
    (nd n hn) e rain links sep
  have first (i) : R (i,0)=ends (i,0) := (rf i).trans ((ef (i,0)).trans (tf i))
  have last (i) : R (i,Fin.last (4*r+3))=ends (i,1) :=
    (rl i).trans ((el (i,Fin.last r)).trans (tl i))
  refine ⟨R,first,last,?_,globalRain,?_,?_⟩
  · intro i j j0 jl
    have cover : R (i,j)=ends (i,0) ∨ R (i,j)=ends (i,1) ∨ R (i,j) ∈ V₁ ∪ V₂ := by
      obtain ⟨a,s,at_e⟩ := vertices i j
      rw [at_e]
      rcases ecover (i,a) s with h|h|h
      · rw [h]
        rcases tcover i a 0 with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (mem_union_left _ h))
      · rw [h]
        rcases tcover i a 1 with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (mem_union_left _ h))
      · exact Or.inr (Or.inr (mem_union_right _ h))
    rcases cover with h|h|h
    · exact (j0 (congrArg Prod.snd (R.injective (h.trans (first i).symm)))).elim
    · exact (jl (congrArg Prod.snd (R.injective (h.trans (last i).symm)))).elim
    · exact h
  · intro i j
    rcases colours i j with ⟨a,s,h⟩|⟨a,h⟩
    · rw [h]
      exact mem_union_right _ (palette (i,a) s)
    · rw [h,bridge]
      exact mem_union_left _ (mem_image_of_mem c (mem_univ (i,a)))
  · intro i a
    obtain ⟨j,h⟩ := covered i a
    exact ⟨j,h.trans (bridge i a)⟩

end KotzigSmallColourPaths
