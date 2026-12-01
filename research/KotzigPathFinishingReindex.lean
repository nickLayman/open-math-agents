import research.KotzigParentPathFinishing

/-! # The exact path finisher with a single finite path index -/
namespace KotzigPathFinishingReindex
open Finset KotzigRainbowPathFamily KotzigCyclicPrescribed KotzigReservoir KotzigCoupling

noncomputable def reindex {I J V K : Type*} {c : V → V → K} {u v : I → V}
    {U : Finset V} {k : ℕ} (e : J ≃ I) (P : Family c u v U k) :
    Family c (u ∘ e) (v ∘ e) U k where
  path := (Equiv.prodCongr e (Equiv.refl (Fin (k+1)))).toEmbedding.trans P.path
  first i := P.first (e i)
  last i := P.last (e i)
  inside i j h0 hk := P.inside (e i) j h0 hk
  rainbow := by
    intro a b eq
    have same := @P.rainbow (e a.1,a.2) (e b.1,b.2) eq
    exact Prod.ext (e.injective (congrArg (fun z : I × Fin k => z.1) same))
      (congrArg (fun z : I × Fin k => z.2) same)

theorem palette {I J V K : Type*} [Fintype I] [Fintype J] [DecidableEq K]
    {c : V → V → K} {u v : I → V} {U : Finset V} {k : ℕ}
    (e : J ≃ I) (P : Family c u v U k) : (reindex e P).palette=P.palette := by
  ext d
  simp only [Family.palette,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,j⟩,eq⟩
    exact ⟨(e i,j),eq⟩
  · rintro ⟨⟨i,j⟩,eq⟩
    refine ⟨(e.symm i,j),?_⟩
    change c (P.path (e (e.symm i),j.castSucc)) (P.path (e (e.symm i),j.succ))=d
    simpa only [Equiv.apply_symm_apply] using eq

theorem family {n m m₁ m₂ m₃ k : ℕ} (hn : 0 < n) (count : m₁+m₂+m₃=m)
    (V : Finset (Host n)) (D : Finset (Fin n)) (W : Fin n ⊕ Host n → Bool)
    (good : KotzigParentPathFinishing.Finishes hn m₁ m₂ m₃ k V D W)
    (ends : (Fin m × Fin 2) ↪ Host n)
    (fresh : Disjoint (V ∪ bitSet (fun x => W (.inr x))) (univ.image ends))
    (T : Finset (Fin n)) (contains : D ∪ rainbowPool W ⊆ T) (total : T.card=m*k) :
    ∃ P : Family (KotzigRandomSwitcher.nd n hn) (fun i => ends (i,0)) (fun i => ends (i,1))
      (V ∪ bitSet (fun x => W (.inr x))) k, P.palette=T := by
  classical
  let e : ((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) ≃ Fin m := Fintype.equivOfCardEq (by simpa using count)
  let E := (Equiv.prodCongr e (Equiv.refl (Fin 2))).toEmbedding.trans ends
  have sub : univ.image E ⊆ univ.image ends := by
    intro x hx
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(e i,j),mem_univ _,rfl⟩
  obtain ⟨Q,hq⟩ := good E (fresh.mono_right sub) T contains (by simpa only [count] using total)
  let P := reindex e.symm Q
  refine ⟨⟨P.path,?_,?_,P.inside,P.rainbow⟩,?_⟩
  · intro i
    change Q.path (e.symm i,0)=ends (i,0)
    rw [Q.first]
    simp [E]
  · intro i
    change Q.path (e.symm i,Fin.last k)=ends (i,1)
    rw [Q.last]
    simp [E]
  · change P.palette=T
    exact (palette e.symm Q).trans hq

end KotzigPathFinishingReindex
