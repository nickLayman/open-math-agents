import research.KotzigFinishingLaw

/-! # Index a near-perfect matching by the original source labels -/
namespace KotzigIndexedMatching
open Finset KotzigDistributive KotzigRandomSwitcher

theorem index {J V K : Type*} [Fintype J] [DecidableEq J] [DecidableEq V] [DecidableEq K]
    (c : V → V → K) (x : J ↪ V) (S W : Finset V) (G : Finset K) (M : Finset (V × V))
    (sub : S ⊆ univ.image x) (cover : Covers c M S W G) :
    ∃ (A : Finset J) (f : A ↪ V), A.card=S.card ∧
      (∀ a, f a ∈ W) ∧ Function.Injective (fun a : A => c (x a) (f a)) ∧
      ∀ a : A, c (x a) (f a) ∈ G := by
  classical
  let A := univ.filter (fun j => x j ∈ S)
  have image : A.image x=S := by
    ext v
    constructor
    · intro hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hj).2
    · intro hv
      obtain ⟨j,_,eq⟩ := mem_image.mp (sub hv)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hv⟩,eq⟩
  have found (a : A) : ∃ e ∈ M, e.1=x a := by
    apply mem_image.mp
    rw [cover.sources]
    exact (mem_filter.mp a.property).2
  choose e em source using found
  let f : A ↪ V := ⟨fun a => (e a).2,by
    intro a b eq
    have same := cover.target_inj (em a) (em b) eq
    apply Subtype.ext
    apply x.injective
    exact (source a).symm.trans ((congrArg Prod.fst same).trans (source b))⟩
  refine ⟨A,f,?_,?_,?_,?_⟩
  · rw [← image,card_image_of_injective _ x.injective]
  · intro a
    exact cover.targets (mem_image_of_mem _ (em a))
  · intro a b eq
    change c (x a) (e a).2=c (x b) (e b).2 at eq
    rw [← source a,← source b] at eq
    have same := cover.colour_inj (em a) (em b) eq
    apply Subtype.ext
    apply x.injective
    exact (source a).symm.trans ((congrArg Prod.fst same).trans (source b))
  · intro a
    rw [← source a]
    exact cover.colours ▸ mem_image_of_mem _ (em a)

theorem middle {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (hn : 0 < n)
    (W : Finset (Fin (2*n+1))) (D : Finset (Fin n)) (q b : ℕ)
    (ready : KotzigFinishingLaw.middle hn W D q b) (x : J ↪ Fin (2*n+1))
    (fresh : Disjoint (univ.image x) W) (room : Fintype.card J ≤ q) :
    ∃ (A : Finset J) (f : A ↪ Fin (2*n+1)), Fintype.card J ≤ A.card+b ∧
      (∀ a, f a ∈ W) ∧ Function.Injective (fun a : A => nd n hn (x a) (f a)) ∧
      ∀ a : A, nd n hn (x a) (f a) ∈ D := by
  classical
  have size : (univ.image x).card=Fintype.card J := by simp [card_image_of_injective _ x.injective]
  obtain ⟨S,G,M,sub,gd,near,cover⟩ := ready (univ.image x) fresh (size ▸ room)
  obtain ⟨A,f,sz,inside,rain,palette⟩ := index (nd n hn) x S W G M sub cover
  refine ⟨A,f,?_,inside,rain,fun a => gd (palette a)⟩
  omega

end KotzigIndexedMatching
