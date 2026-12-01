import research.KotzigDistributive

/-! # An indexed matching using every prescribed colour -/
namespace KotzigPrescribedEdges
open Finset KotzigRandomSwitcher

theorem choose {I V K : Type*} [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq K]
    (colour : V → V → K) (sym : ∀ u v, colour u v=colour v u)
    (two : ∀ u d, (neighbours colour u d).card=2) (c : I → K) (pool avoid : Finset V)
    (replete : ∀ i, (avoid.card+2*Fintype.card I)*4 < (edges colour pool pool (c i)).card) :
    ∃ E : (I × Fin 2) ↪ V, (∀ i s, E (i,s) ∈ pool \ avoid) ∧
      ∀ i, colour (E (i,0)) (E (i,1))=c i := by
  classical
  let ix := Fintype.equivFin I
  obtain ⟨f,ok,apart⟩ := KotzigSwitcher.choose_bases
    (fun j : Fin (Fintype.card I) => edges colour pool pool (c (ix.symm j))) avoid
    (fun j w => edge_load colour sym two pool pool (c (ix.symm j)) w)
    (fun j => lt_of_le_of_lt (by have := j.isLt; omega) (replete (ix.symm j)))
  let a (i : I) := (f (ix i)).1
  let b (i : I) := (f (ix i)).2
  have valid (i : I) := mem_filter.mp (ok (ix i)).1
  have ne (i) : a i ≠ b i := (valid i).2.1
  let E (p : I × Fin 2) : V := ![a p.1,b p.1] p.2
  have mem (i s) : E (i,s) ∈ ({a i,b i} : Finset V) := by
    fin_cases s <;> simp [E]
  have inj : Function.Injective E := by
    rintro ⟨i,s⟩ ⟨j,t⟩ eq
    by_cases ij : i=j
    · subst j
      have h := ne i
      fin_cases s <;> fin_cases t <;> simp_all [E]
      exact (ne i eq.symm).elim
    · have dis := apart (fun h => ij (ix.injective h))
      exact (disjoint_left.mp dis (mem i s) (eq.symm ▸ mem j t)).elim
  refine ⟨⟨E,inj⟩,?_,?_⟩
  · intro i s
    change E (i,s) ∈ pool \ avoid
    have inside := mem_product.mp (valid i).1
    have out := (ok (ix i)).2
    fin_cases s
    · exact mem_sdiff.mpr ⟨inside.1,out.1⟩
    · exact mem_sdiff.mpr ⟨inside.2,out.2⟩
  · intro i
    simpa [E,a,b] using (valid i).2.2

end KotzigPrescribedEdges
