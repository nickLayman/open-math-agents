import research.KotzigBarePathRetained
import research.KotzigRainbowPathFamily

/-! # Extending a core embedding along a prescribed path family -/
namespace KotzigBarePathExtension
open Classical
open Finset SimpleGraph KotzigWalkBlocks KotzigBarePathCore KotzigBarePathShortcut
  KotzigRainbowPathFamily
variable {A V K : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A}
  {k m : ℕ}

noncomputable def split (F : Blocks G (k+1) m) : (core F ⊕ (Fin m × Fin (k-1))) ≃ A := by
  classical
  apply Equiv.ofBijective (Sum.elim Subtype.val (inner F))
  constructor
  · intro x y eq
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext eq)
      | inr y =>
        change x.val=inner F y at eq
        have inside : inner F y ∈ interior F := mem_image_of_mem _ (mem_univ y)
        exact ((mem_sdiff.mp x.property).2 (eq.symm ▸ inside)).elim
    | inr x =>
      cases y with
      | inl y =>
        change inner F x=y.val at eq
        have inside : inner F x ∈ interior F := mem_image_of_mem _ (mem_univ x)
        exact ((mem_sdiff.mp y.property).2 (eq ▸ inside)).elim
      | inr y => exact congrArg Sum.inr ((inner F).injective eq)
  · intro x
    by_cases hc : x ∈ core F
    · exact ⟨.inl ⟨x,hc⟩,rfl⟩
    · have hi : x ∈ interior F := by simpa only [core,mem_sdiff,mem_univ,true_and,not_not] using hc
      obtain ⟨z,_,eq⟩ := mem_image.mp hi
      exact ⟨.inr z,eq⟩

@[simp] theorem split_left (F : Blocks G (k+1) m) (x : core F) : split F (.inl x)=x.val := rfl
@[simp] theorem split_right (F : Blocks G (k+1) m) (z : Fin m × Fin (k-1)) : split F (.inr z)=inner F z := rfl

/-- The path interiors are fresh from the entire embedded core. -/
noncomputable def extend (F : Blocks G (k+1) m) (c : V → V → K) (g : core F ↪ V)
    (U : Finset V) (fresh : ∀ x, g x ∉ U)
    (P : Family c (fun i => g (left F i)) (fun i => g (right F i)) U k) : A ↪ V := by
  let f : core F ⊕ (Fin m × Fin (k-1)) → V := Sum.elim g (fun z => P.path (z.1,index z.2))
  have inside (z : Fin m × Fin (k-1)) : P.path (z.1,index z.2) ∈ U := by
    apply P.inside
    · intro h
      have v := congrArg Fin.val h
      dsimp [index] at v
      omega
    · intro h
      have v := congrArg Fin.val h
      dsimp [index] at v
      have lt := z.2.isLt
      omega
  have inj : Function.Injective f := by
    intro x y eq
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (g.injective eq)
      | inr y =>
        change g x=P.path (y.1,index y.2) at eq
        exact (fresh x (eq.symm ▸ inside y)).elim
    | inr x =>
      cases y with
      | inl y =>
        change P.path (x.1,index x.2)=g y at eq
        exact (fresh y (eq ▸ inside x)).elim
      | inr y =>
        have same := P.path.injective eq
        have first := congrArg (fun z : Fin m × Fin (k+1) => z.1) same
        change x.1=y.1 at first
        have last := congrArg (fun z : Fin m × Fin (k+1) => z.2.val) same
        apply congrArg Sum.inr
        apply Prod.ext first
        apply Fin.ext
        dsimp [index] at last
        omega
  exact (split F).symm.toEmbedding.trans ⟨f,inj⟩

theorem extend_core (F : Blocks G (k+1) m) (c : V → V → K) (g : core F ↪ V)
    (U : Finset V) (fresh : ∀ x, g x ∉ U)
    (P : Family c (fun i => g (left F i)) (fun i => g (right F i)) U k) (x : core F) :
    extend F c g U fresh P x.val=g x := by
  change Sum.elim g (fun z => P.path (z.1,index z.2)) ((split F).symm x.val)=g x
  rw [show x.val=split F (.inl x) from rfl,Equiv.symm_apply_apply]
  rfl

theorem extend_path (F : Blocks G (k+1) m) (c : V → V → K) (g : core F ↪ V)
    (U : Finset V) (fresh : ∀ x, g x ∉ U)
    (P : Family c (fun i => g (left F i)) (fun i => g (right F i)) U k)
    (i : Fin m) (j : Fin (k+1)) : extend F c g U fresh P (F.v (i,j))=P.path (i,j) := by
  by_cases zero : j=0
  · subst j
    exact (extend_core F c g U fresh P (left F i)).trans (P.first i).symm
  by_cases last : j=Fin.last k
  · subst j
    exact (extend_core F c g U fresh P (right F i)).trans (P.last i).symm
  have positive : 0 < j.val := by have h : j.val ≠ 0 := fun h => zero (Fin.ext h); omega
  have small : j.val < k := by have h : j.val ≠ k := fun h => last (Fin.ext h); omega
  let z : Fin m × Fin (k-1) := (i,⟨j.val-1,by omega⟩)
  have idx : index z.2=j := by apply Fin.ext; dsimp [index,z]; omega
  have eq : F.v (i,j)=split F (.inr z) := by change F.v (i,j)=F.v (i,index z.2); rw [idx]
  change Sum.elim g (fun z => P.path (z.1,index z.2)) ((split F).symm (F.v (i,j)))=P.path (i,j)
  rw [eq,Equiv.symm_apply_apply]
  change P.path (i,index z.2)=P.path (i,j)
  rw [idx]

end KotzigBarePathExtension
