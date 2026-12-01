import research.KotzigPathJunctions

/-! # Choose all intermediate junctions for a family of paths -/
namespace KotzigGroupedJunctions
open Finset

theorem adjoin {I V : Type*} [DecidableEq V] (r : ℕ)
    (ends : (I × Fin 2) ↪ V) (f : (I × Fin r) ↪ V) (pool : Finset V)
    (fp : ∀ i j, f (i,j) ∈ pool)
    (free : ∀ i j k s, f (i,j) ≠ ends (k,s)) :
    ∃ a : (I × Fin (r+1+1)) ↪ V,
      (∀ i, a (i,0)=ends (i,0)) ∧ (∀ i, a (i,Fin.last (r+1))=ends (i,1)) ∧
      (∀ i (j : Fin r), a (i,j.castSucc.succ)=f (i,j)) ∧
      (∀ i (j : Fin r), a (i,j.castSucc.succ) ∈ pool) ∧
      (∀ i j, a (i,j)=ends (i,0) ∨ a (i,j)=ends (i,1) ∨ a (i,j) ∈ pool) := by
  let a (p : I × Fin (r+1+1)) : V :=
    (Fin.cons (ends (p.1,0)) (Fin.snoc (fun j : Fin r => f (p.1,j)) (ends (p.1,1))) :
      Fin (r+1+1) → V) p.2
  have first (i) : a (i,0)=ends (i,0) := rfl
  have last (i) : a (i,Fin.last (r+1))=ends (i,1) := by simp [a]
  have middle (i) (j : Fin r) : a (i,j.castSucc.succ)=f (i,j) := by simp [a]
  have inj : Function.Injective a := by
    rintro ⟨i,s⟩ ⟨j,t⟩ eq
    induction s using Fin.cases with
    | zero =>
      induction t using Fin.cases with
      | zero =>
        rw [first,first] at eq
        exact congrArg (fun k => (k,0)) (congrArg Prod.fst (ends.injective eq))
      | succ t =>
        induction t using Fin.lastCases with
        | last =>
          have eq' : ends (i,0)=ends (j,1) := by simpa [a] using eq
          have impossible := congrArg (fun p => p.2.val) (ends.injective eq')
          simp at impossible
        | cast t =>
          have eq' : ends (i,0)=f (j,t) := by simpa [a] using eq
          exact (free j t i 0 eq'.symm).elim
    | succ s =>
      induction s using Fin.lastCases with
      | last =>
        induction t using Fin.cases with
        | zero =>
          have eq' : ends (i,1)=ends (j,0) := by simpa [a] using eq
          have impossible := congrArg (fun p => p.2.val) (ends.injective eq')
          simp at impossible
        | succ t =>
          induction t using Fin.lastCases with
          | last =>
            have eq' : ends (i,1)=ends (j,1) := by simpa [a] using eq
            exact congrArg (fun k => (k,(Fin.last r).succ)) (congrArg Prod.fst (ends.injective eq'))
          | cast t =>
            have eq' : ends (i,1)=f (j,t) := by simpa [a] using eq
            exact (free j t i 1 eq'.symm).elim
      | cast s =>
        induction t using Fin.cases with
        | zero =>
          have eq' : f (i,s)=ends (j,0) := by simpa [a] using eq
          exact (free i s j 0 eq').elim
        | succ t =>
          induction t using Fin.lastCases with
          | last =>
            have eq' : f (i,s)=ends (j,1) := by simpa [a] using eq
            exact (free i s j 1 eq').elim
          | cast t =>
            have eq' : f (i,s)=f (j,t) := by simpa [a] using eq
            exact congrArg (fun p : I × Fin r => (p.1,p.2.castSucc.succ)) (f.injective eq')
  refine ⟨⟨a,inj⟩,first,last,middle,fun i j => ?_,?_⟩
  · change a (i,j.castSucc.succ) ∈ pool
    rw [middle]
    exact fp i j
  · intro i j
    change a (i,j)=_ ∨ a (i,j)=_ ∨ a (i,j) ∈ pool
    induction j using Fin.cases with
    | zero => exact Or.inl (first i)
    | succ j =>
      induction j using Fin.lastCases with
      | last => exact Or.inr (Or.inl (last i))
      | cast j => exact Or.inr (Or.inr (by rw [middle]; exact fp i j))

theorem choose {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (r : ℕ) (ends : (I × Fin 2) ↪ V) (pool : Finset V)
    (room : Fintype.card I*(r+2) ≤ pool.card) :
    ∃ a : (I × Fin (r+1+1)) ↪ V,
      (∀ i, a (i,0)=ends (i,0)) ∧ (∀ i, a (i,Fin.last (r+1))=ends (i,1)) ∧
      (∀ i (j : Fin r), a (i,j.castSucc.succ) ∈ pool) ∧
      (∀ i j, a (i,j)=ends (i,0) ∨ a (i,j)=ends (i,1) ∨ a (i,j) ∈ pool) := by
  classical
  let S := pool \ univ.image ends
  have cap : Fintype.card (I × Fin r) ≤ Fintype.card S := by
    have loss : (pool ∩ univ.image ends).card ≤ (univ.image ends).card :=
      card_le_card inter_subset_right
    have count := card_sdiff_add_card_inter pool (univ.image ends)
    have ec : (univ.image ends).card=Fintype.card I*2 := by
      simp [card_image_of_injective _ ends.injective]
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    dsimp [S]
    rw [ec] at loss
    nlinarith
  obtain ⟨f₀⟩ : Nonempty ((I × Fin r) ↪ S) := Function.Embedding.nonempty_of_card_le cap
  let f : (I × Fin r) ↪ V := f₀.trans (Function.Embedding.subtype _)
  have fp (i j) : f (i,j) ∈ pool := (mem_sdiff.mp (f₀ (i,j)).property).1
  have free (i j) (k : I) (s : Fin 2) : f (i,j) ≠ ends (k,s) := by
    intro eq
    apply (mem_sdiff.mp (f₀ (i,j)).property).2
    change f (i,j) ∈ univ.image ends
    rw [eq]
    exact mem_image_of_mem ends (mem_univ (k,s))
  obtain ⟨a,first,last,_,inside,cover⟩ := adjoin r ends f pool fp free
  exact ⟨a,first,last,inside,cover⟩

end KotzigGroupedJunctions
