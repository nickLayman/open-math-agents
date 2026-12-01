import research.KotzigExactPathAssembly

/-! # Choose the absorbing palette before the two covering stages

This is the finite assembly in MPS Section 5.5. The three construction
properties below remain hypotheses until the random reservoirs are supplied.
-/
namespace KotzigExactPathFinisher
open Finset KotzigRainbowPathFamily

theorem finish {I J H V K : Type*} [Fintype I] [Fintype J] [Fintype H]
    [DecidableEq V] [DecidableEq K] (k : ℕ) (c : V → V → K)
    (ends : (((I ⊕ J) ⊕ H) × Fin 2) ↪ V) (U W Z : Finset V)
    (T C B E : Finset K) (cb : C ⊆ T) (bt : B ⊆ T) (et : E ⊆ T)
    (ce : Disjoint C (B ∪ E)) (be : Disjoint B E)
    (uw : Disjoint U W) (uwz : Disjoint (U ∪ W) Z)
    (fresh : Disjoint (U ∪ W ∪ Z) (univ.image ends))
    (s t : ℕ) (total : T.card=(Fintype.card I+Fintype.card J+Fintype.card H)*k)
    (bsize : B.card+s=Fintype.card J*k+t)
    (first : ∀ A, C ⊆ A → A ⊆ T → A.card=Fintype.card I*k+s →
      ∃ P : Family c (fun i => ends (.inl (.inl i),0)) (fun i => ends (.inl (.inl i),1)) U k,
        P.palette ⊆ A)
    (second : ∀ R ⊆ T, Disjoint R B → R.card=s →
      ∃ P : Family c (fun i => ends (.inl (.inr i),0)) (fun i => ends (.inl (.inr i),1)) W k,
        R ⊆ P.palette ∧ P.palette ⊆ R ∪ B)
    (absorber : ∃ D ⊆ E, D.card+t=Fintype.card H*k ∧
      ∀ R ⊆ B, R.card=t →
        ∃ P : Family c (fun i => ends (.inr i,0)) (fun i => ends (.inr i,1)) Z k,
          P.palette=D ∪ R) :
    ∃ P : Family c (fun i => ends (i,0)) (fun i => ends (i,1)) (U ∪ W ∪ Z) k,
      P.palette=T := by
  classical
  obtain ⟨D,de,dsize,absorb⟩ := absorber
  let A := T \ (B ∪ D)
  have bd : Disjoint B D := be.mono_right de
  have bdsub : B ∪ D ⊆ T := union_subset bt (de.trans et)
  have asub : A ⊆ T := sdiff_subset
  have ca : C ⊆ A := by
    intro x hx
    apply mem_sdiff.mpr
    refine ⟨cb hx,?_⟩
    intro hd
    apply disjoint_left.mp ce hx
    rcases mem_union.mp hd with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (de h)
  have ab : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hb
    exact (mem_sdiff.mp hx).2 (mem_union_left _ hb)
  have ad : Disjoint A D := by
    apply disjoint_left.mpr
    intro x hx hd
    exact (mem_sdiff.mp hx).2 (mem_union_right _ hd)
  have asize : A.card=Fintype.card I*k+s := by
    have count := card_sdiff_add_card_eq_card bdsub
    rw [card_union_of_disjoint bd] at count
    rw [Nat.add_mul,Nat.add_mul] at total
    change A.card+(B.card+D.card)=T.card at count
    omega
  have all : A ∪ B ∪ D=T := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h|h
      · rcases mem_union.mp h with h|h
        · exact asub h
        · exact bt h
      · exact et (de h)
    · intro hx
      by_cases hb : x ∈ B
      · exact mem_union_left _ (mem_union_right _ hb)
      by_cases hd : x ∈ D
      · exact mem_union_right _ hd
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,by simpa [hb,hd]⟩))
  obtain ⟨P,pc⟩ := KotzigExactPathAssembly.assemble k c ends U W Z A B D uw uwz fresh
    ab (disjoint_union_left.mpr ⟨ad,bd⟩) s t asize bsize (first A ca asub asize)
    (fun R ra rs => second R (ra.trans asub) (ab.mono_left ra) rs) absorb
  exact ⟨P,pc.trans all⟩

end KotzigExactPathFinisher
