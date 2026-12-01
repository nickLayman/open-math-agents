import research.KotzigBareBudget

/-! # The exact core after deleting interiors of disjoint bare paths -/
namespace KotzigBarePathCore
open Finset SimpleGraph KotzigWalkBlocks
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A} [DecidableRel G.Adj]
  {k m : ℕ}

def index (j : Fin (k-1)) : Fin (k+1) := ⟨j.val+1,by omega⟩

def inner (F : Blocks G (k+1) m) : (Fin m × Fin (k-1)) ↪ A :=
  ⟨fun z => F.v (z.1,index z.2),by
    intro a b eq
    have same := F.v.injective eq
    refine Prod.ext (congrArg (fun z : Fin m × Fin (k+1) => z.1) same) ?_
    apply Fin.ext
    have values := congrArg (fun z : Fin m × Fin (k+1) => z.2.val) same
    dsimp [index] at values
    omega⟩

def interior (F : Blocks G (k+1) m) : Finset A := univ.image (inner F)
def core (F : Blocks G (k+1) m) : Finset A := univ \ interior F

theorem mem_interior (F : Blocks G (k+1) m) (x : A) :
    x ∈ interior F ↔ ∃ (i : Fin m) (j : Fin (k+1)), 0 < j.val ∧ j.val < k ∧ F.v (i,j)=x := by
  constructor
  · intro hx
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,index j,by dsimp [index]; omega,by dsimp [index]; omega,rfl⟩
  · rintro ⟨i,j,positive,small,rfl⟩
    let a : Fin (k-1) := ⟨j.val-1,by omega⟩
    have eq : index a=j := by apply Fin.ext; dsimp [index,a]; omega
    apply mem_image.mpr
    exact ⟨(i,a),mem_univ _,by change F.v (i,index a)=F.v (i,j); rw [eq]⟩

theorem at_vertex (F : Blocks G (k+1) m) (i : Fin m) (j : Fin (k+1)) :
    F.v (i,j) ∈ core F ↔ j.val=0 ∨ j.val=k := by
  simp only [core,mem_sdiff,mem_univ,true_and,mem_interior]
  constructor
  · intro h
    by_contra! no
    exact h ⟨i,j,by omega,by omega,rfl⟩
  · intro endpoint ⟨a,b,b0,bk,eq⟩
    have same := F.v.injective eq
    have values := congrArg (fun z : Fin m × Fin (k+1) => z.2.val) same
    dsimp only at values
    omega

theorem interior_card (F : Blocks G (k+1) m) : (interior F).card=m*(k-1) := by
  simp only [interior,card_image_of_injective _ (inner F).injective,card_univ,
    Fintype.card_prod,Fintype.card_fin]

theorem core_card (F : Blocks G (k+1) m) : (core F).card+m*(k-1)=Fintype.card A := by
  have h := card_sdiff_add_card_eq_card (subset_univ (interior F))
  simpa only [core,interior_card,card_univ] using h

theorem only (F : Blocks G (k+1) m) (two : ∀ z, G.degree (F.v z)=2)
    (i : Fin m) (a j c : Fin (k+1)) (aj : a.val+1=j.val) (jc : j.val+1=c.val)
    (x : A) (edge : G.Adj (F.v (i,j)) x) : x=F.v (i,a) ∨ x=F.v (i,c) := by
  have ne : F.v (i,a) ≠ F.v (i,c) := by
    intro eq
    have values := congrArg (fun z : Fin m × Fin (k+1) => z.2.val) (F.v.injective eq)
    dsimp only at values
    omega
  have seteq : {F.v (i,a),F.v (i,c)}=G.neighborFinset (F.v (i,j)) := by
    apply eq_of_subset_of_card_le
    · apply insert_subset_iff.mpr
      exact ⟨(G.mem_neighborFinset _ _).mpr (F.chain i a j aj).symm,
        singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr (F.chain i j c jc))⟩
    · rw [card_neighborFinset_eq_degree,two,card_insert_of_notMem (by simpa using ne),card_singleton]
  have mem := (G.mem_neighborFinset _ _).mpr edge
  simpa only [← seteq,mem_insert,mem_singleton] using mem

theorem boundary (F : Blocks G (k+1) m) (two : ∀ z, G.degree (F.v z)=2)
    (i : Fin m) (j : Fin (k+1)) (positive : 0 < j.val) (small : j.val < k)
    (x : A) (xc : x ∈ core F) (edge : G.Adj (F.v (i,j)) x) :
    (j.val=1 ∧ x=F.v (i,0)) ∨ (j.val+1=k ∧ x=F.v (i,Fin.last k)) := by
  let a : Fin (k+1) := ⟨j.val-1,by omega⟩
  let c : Fin (k+1) := ⟨j.val+1,by omega⟩
  rcases only F two i a j c (by dsimp [a]; omega) rfl x edge with eq|eq
  · have active := (at_vertex F i a).mp (eq ▸ xc)
    have aj : a.val=j.val-1 := rfl
    have a0 : a=0 := Fin.ext (by dsimp; omega)
    exact .inl ⟨by omega,by simpa only [a0] using eq⟩
  · have active := (at_vertex F i c).mp (eq ▸ xc)
    have cj : c.val=j.val+1 := rfl
    have ck : c=Fin.last k := Fin.ext (by dsimp; omega)
    exact .inr ⟨by omega,by simpa only [ck] using eq⟩

end KotzigBarePathCore
