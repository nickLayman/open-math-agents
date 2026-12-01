import research.KotzigPathAppend

/-! # Join disjoint three-edge paths by single prescribed-colour edges -/
namespace KotzigAlternatingPaths
open Finset

def innerIndex {r : ℕ} (i : Fin (r+1)) (s : Fin 3) : Fin (4*r+3) :=
  ⟨4*i.val+s.val,by omega⟩

def bridgeIndex {r : ℕ} (i : Fin r) : Fin (4*r+3) := ⟨4*i.val+3,by omega⟩

theorem edge_cases {r : ℕ} (j : Fin (4*r+3)) :
    (∃ i s, j=innerIndex i s) ∨ ∃ i, j=bridgeIndex i := by
  by_cases h : j.val%4 < 3
  · exact Or.inl ⟨⟨j.val/4,by omega⟩,⟨j.val%4,h⟩,Fin.ext (by dsimp [innerIndex]; omega)⟩
  · exact Or.inr ⟨⟨j.val/4,by omega⟩,Fin.ext (by dsimp [bridgeIndex]; omega)⟩

def flatten {V : Type*} {r : ℕ} (e : (Fin (r+1) × Fin 4) ↪ V) : Fin (4*r+4) ↪ V :=
  ⟨fun j => e (⟨j.val/4,by omega⟩,⟨j.val%4,by omega⟩),by
    intro i j eq
    have p := e.injective eq
    have a := congrArg (fun z => z.1.val) p
    have b := congrArg (fun z => z.2.val) p
    apply Fin.ext
    dsimp at a b
    omega⟩

theorem at_index {V : Type*} {r : ℕ} (e : (Fin (r+1) × Fin 4) ↪ V)
    (i : Fin (r+1)) (s : Fin 4) :
    flatten e ⟨4*i.val+s.val,by omega⟩=e (i,s) := by
  change e (⟨(4*i.val+s.val)/4,_⟩,⟨(4*i.val+s.val)%4,_⟩)=e (i,s)
  congr 1
  apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

theorem inner {V K : Type*} {r : ℕ} (c : V → V → K) (e : (Fin (r+1) × Fin 4) ↪ V)
    (i : Fin (r+1)) (s : Fin 3) :
    c (flatten e (innerIndex i s).castSucc) (flatten e (innerIndex i s).succ)=
      c (e (i,s.castSucc)) (e (i,s.succ)) := by
  change c (flatten e ⟨4*i.val+s.val,_⟩) (flatten e ⟨4*i.val+s.val+1,_⟩)=_
  simpa only [innerIndex,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc] using
    congrArg₂ c (at_index e i s.castSucc) (at_index e i s.succ)

theorem bridge {V K : Type*} {r : ℕ} (c : V → V → K) (e : (Fin (r+1) × Fin 4) ↪ V)
    (i : Fin r) :
    c (flatten e (bridgeIndex i).castSucc) (flatten e (bridgeIndex i).succ)=
      c (e (i.castSucc,3)) (e (i.succ,0)) := by
  have eq : (bridgeIndex i).succ = (⟨4*i.succ.val+0,by omega⟩ : Fin (4*r+4)) :=
    Fin.ext (by dsimp [bridgeIndex]; omega)
  rw [eq]
  exact congrArg₂ c (at_index e i.castSucc 3) (at_index e i.succ 0)

theorem assemble {V K : Type*} [DecidableEq V] [DecidableEq K] {r : ℕ}
    (c : V → V → K) (e : (Fin (r+1) × Fin 4) ↪ V)
    (internal : Function.Injective (fun p : Fin (r+1) × Fin 3 => c (e (p.1,p.2.castSucc)) (e (p.1,p.2.succ))))
    (links : Function.Injective (fun i : Fin r => c (e (i.castSucc,3)) (e (i.succ,0))))
    (separate : Disjoint
      (univ.image (fun p : Fin (r+1) × Fin 3 => c (e (p.1,p.2.castSucc)) (e (p.1,p.2.succ))))
      (univ.image (fun i : Fin r => c (e (i.castSucc,3)) (e (i.succ,0))))) :
    ∃ R : Fin (4*r+4) ↪ V, R 0=e (0,0) ∧ R (Fin.last (4*r+3))=e (Fin.last r,3) ∧
      univ.image R=univ.image e ∧
      Function.Injective (fun j : Fin (4*r+3) => c (R j.castSucc) (R j.succ)) ∧
      univ.image (fun j : Fin (4*r+3) => c (R j.castSucc) (R j.succ)) =
        univ.image (fun p : Fin (r+1) × Fin 3 => c (e (p.1,p.2.castSucc)) (e (p.1,p.2.succ))) ∪
        univ.image (fun i : Fin r => c (e (i.castSucc,3)) (e (i.succ,0))) := by
  classical
  refine ⟨flatten e,at_index e 0 0,?_,?_,?_,?_⟩
  · exact at_index e (Fin.last r) 3
  · ext v
    constructor
    · rintro hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem e (mem_univ ((⟨j.val/4,by omega⟩ : Fin (r+1)),(⟨j.val%4,by omega⟩ : Fin 4)))
    · intro hv
      obtain ⟨⟨i,s⟩,_,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨⟨4*i.val+s.val,by omega⟩,mem_univ _,at_index e i s⟩
  · intro j l eq
    rcases edge_cases j with ⟨i,s,rfl⟩|⟨i,rfl⟩ <;>
      rcases edge_cases l with ⟨k,t,rfl⟩|⟨k,rfl⟩ <;> dsimp only at eq
    · rw [inner c e i s,inner c e k t] at eq
      have h := @internal (i,s) (k,t) eq
      exact congrArg (fun p : Fin (r+1) × Fin 3 => innerIndex p.1 p.2) h
    · rw [inner c e i s,bridge c e k] at eq
      exact (disjoint_left.mp separate (mem_image_of_mem _ (mem_univ (i,s)))
        (eq.symm ▸ mem_image_of_mem _ (mem_univ k))).elim
    · rw [bridge c e i,inner c e k t] at eq
      exact (disjoint_left.mp separate (mem_image_of_mem _ (mem_univ (k,t)))
        (eq ▸ mem_image_of_mem _ (mem_univ i))).elim
    · rw [bridge c e i,bridge c e k] at eq
      exact congrArg bridgeIndex (links eq)
  · ext d
    constructor
    · intro hd
      obtain ⟨j,_,rfl⟩ := mem_image.mp hd
      rcases edge_cases j with ⟨i,s,rfl⟩|⟨i,rfl⟩
      · rw [inner c e i s]
        exact mem_union_left _ (mem_image_of_mem _ (mem_univ (i,s)))
      · rw [bridge c e i]
        exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    · intro hd
      rcases mem_union.mp hd with hd|hd
      · obtain ⟨⟨i,s⟩,_,rfl⟩ := mem_image.mp hd
        exact mem_image.mpr ⟨innerIndex i s,mem_univ _,inner c e i s⟩
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hd
        exact mem_image.mpr ⟨bridgeIndex i,mem_univ _,bridge c e i⟩

end KotzigAlternatingPaths
