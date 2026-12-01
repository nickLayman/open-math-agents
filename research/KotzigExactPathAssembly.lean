import research.KotzigRainbowPathFamily
import research.KotzigPathPaletteBalance

/-! # Three-stage exact-palette assembly for the Case B path finisher -/
namespace KotzigExactPathAssembly
open Finset KotzigRainbowPathFamily

theorem assemble {I J H V K : Type*} [Fintype I] [Fintype J] [Fintype H]
    [DecidableEq V] [DecidableEq K] (k : ℕ) (c : V → V → K)
    (ends : (((I ⊕ J) ⊕ H) × Fin 2) ↪ V) (U W Z : Finset V) (A B D : Finset K)
    (uw : Disjoint U W) (uwz : Disjoint (U ∪ W) Z)
    (fresh : Disjoint (U ∪ W ∪ Z) (univ.image ends))
    (ab : Disjoint A B) (abd : Disjoint (A ∪ B) D)
    (s t : ℕ) (asize : A.card=Fintype.card I*k+s) (bsize : B.card+s=Fintype.card J*k+t)
    (first : ∃ P : Family c (fun i => ends (.inl (.inl i),0)) (fun i => ends (.inl (.inl i),1)) U k,
      P.palette ⊆ A)
    (second : ∀ R ⊆ A, R.card=s →
      ∃ P : Family c (fun i => ends (.inl (.inr i),0)) (fun i => ends (.inl (.inr i),1)) W k,
        R ⊆ P.palette ∧ P.palette ⊆ R ∪ B)
    (third : ∀ R ⊆ B, R.card=t →
      ∃ P : Family c (fun i => ends (.inr i,0)) (fun i => ends (.inr i,1)) Z k,
        P.palette=D ∪ R) :
    ∃ P : Family c (fun i => ends (i,0)) (fun i => ends (i,1)) (U ∪ W ∪ Z) k,
      P.palette=A ∪ B ∪ D := by
  classical
  obtain ⟨P,pa⟩ := first
  have missing : (A \ P.palette).card=s := by
    rw [card_sdiff_of_subset pa,P.palette_card,asize]
    omega
  obtain ⟨Q,rq,qb⟩ := second (A \ P.palette) sdiff_subset missing
  obtain ⟨rest,pq,pqd,all⟩ := KotzigPathPaletteBalance.balance A B D P.palette Q.palette s t
    (Fintype.card I*k) (Fintype.card J*k) ab abd pa P.palette_card asize rq qb Q.palette_card bsize
  obtain ⟨T,tc⟩ := third (B \ Q.palette) sdiff_subset rest
  let e : ((I ⊕ J) × Fin 2) ↪ V := ⟨fun p => ends (.inl p.1,p.2),by
    intro p q eq
    have h := ends.injective eq
    have ij : p.1=q.1 := Sum.inl.inj (congrArg (fun p => p.1) h)
    have st : p.2=q.2 := congrArg (fun p => p.2) h
    exact Prod.ext ij st⟩
  have sub : univ.image e ⊆ univ.image ends := by
    intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem ends (mem_univ ((Sum.inl p.1 : (I ⊕ J) ⊕ H),p.2))
  obtain ⟨PQ,pqc⟩ := merge c e U W P Q uw ((fresh.mono_left subset_union_left).mono_right sub) pq
  obtain ⟨R,rc⟩ := merge c ends (U ∪ W) Z PQ T uwz fresh (by rw [pqc,tc]; exact pqd)
  exact ⟨R,rc.trans (by rw [pqc,tc]; exact all)⟩

end KotzigExactPathAssembly
