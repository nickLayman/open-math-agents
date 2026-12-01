import research.KotzigGroupedJunctions

/-! # Arrange prescribed edges between the endpoints of short connectors -/
namespace KotzigConnectorTerminals
open Finset

theorem arrange {I V : Type*} [Fintype I] [DecidableEq V] {r : ℕ}
    (ends : (I × Fin 2) ↪ V) (E : ((I × Fin r) × Fin 2) ↪ V) (pool : Finset V)
    (inside : ∀ i j s, E ((i,j),s) ∈ pool)
    (fresh : Disjoint (univ.image E) (univ.image ends)) :
    ∃ T : ((I × Fin (r+1)) × Fin 2) ↪ V,
      (∀ i, T ((i,0),0)=ends (i,0)) ∧
      (∀ i, T ((i,Fin.last r),1)=ends (i,1)) ∧
      (∀ i j, T ((i,j.castSucc),1)=E ((i,j),0)) ∧
      (∀ i j, T ((i,j.succ),0)=E ((i,j),1)) ∧
      ∀ i j s, T ((i,j),s)=ends (i,0) ∨ T ((i,j),s)=ends (i,1) ∨ T ((i,j),s) ∈ pool := by
  classical
  let f : (I × Fin (2*r)) ↪ V := ⟨fun p => E ((p.1,⟨p.2.val/2,by omega⟩),⟨p.2.val%2,by omega⟩),by
    rintro ⟨i,s⟩ ⟨j,t⟩ eq
    have h := E.injective eq
    have ij := congrArg (fun p => p.1.1) h
    have d := congrArg (fun p => p.1.2.val) h
    have m := congrArg (fun p => p.2.val) h
    dsimp at ij d m
    apply Prod.ext
    · exact ij
    · apply Fin.ext; dsimp; omega⟩
  have at_f (i) (j : Fin r) (s : Fin 2) : f (i,⟨2*j.val+s.val,by omega⟩)=E ((i,j),s) := by
    change E ((i,⟨(2*j.val+s.val)/2,_⟩),⟨(2*j.val+s.val)%2,_⟩)=E ((i,j),s)
    congr 1
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Fin.ext; dsimp; omega
    · apply Fin.ext
      dsimp
      omega
  obtain ⟨a,first,last,middle,_,cover⟩ := KotzigGroupedJunctions.adjoin (2*r) ends f pool
    (fun i j => inside i _ _) (by
      intro i j k s eq
      apply disjoint_left.mp fresh (mem_image_of_mem E (mem_univ
        ((i,(⟨j.val/2,by omega⟩ : Fin r)),(⟨j.val%2,by omega⟩ : Fin 2))))
      change f (i,j) ∈ univ.image ends
      rw [eq]
      exact mem_image_of_mem ends (mem_univ (k,s)))
  let T (p : (I × Fin (r+1)) × Fin 2) := a (p.1.1,⟨2*p.1.2.val+p.2.val,by omega⟩)
  have inj : Function.Injective T := by
    rintro ⟨⟨i,j⟩,s⟩ ⟨⟨k,l⟩,t⟩ eq
    have h := a.injective eq
    have ik := congrArg Prod.fst h
    have v := congrArg (fun p => p.2.val) h
    dsimp at ik v
    have jl : j=l := Fin.ext (by omega)
    have st : s=t := Fin.ext (by omega)
    exact Prod.ext (Prod.ext ik jl) st
  refine ⟨⟨T,inj⟩,first,?_,?_,?_,fun i j s => cover i _⟩
  · intro i
    exact last i
  · intro i j
    change a (i,⟨2*j.val+1,_⟩)=E ((i,j),0)
    calc
      _ = f (i,⟨2*j.val+0,by omega⟩) := middle i ⟨2*j.val,by omega⟩
      _ = _ := at_f i j 0
  · intro i j
    change a (i,⟨2*(j.val+1)+0,_⟩)=E ((i,j),1)
    have index : (⟨2*(j.val+1)+0,by omega⟩ : Fin (2*r+1+1))=
        (⟨2*j.val+1,by omega⟩ : Fin (2*r)).castSucc.succ := Fin.ext (by dsimp; omega)
    rw [index,middle]
    exact at_f i j 1

end KotzigConnectorTerminals
