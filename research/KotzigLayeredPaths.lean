import Mathlib.Tactic

/-! # Interleave prescribed edges with the shared vertices of matching layers -/
namespace KotzigLayeredPaths
open Finset

def edgeVertex {r : ℕ} (j : Fin (r+1)) (s : Fin 2) : Fin (3*r+2) :=
  ⟨3*j.val+s.val,by omega⟩

def jointVertex {r : ℕ} (j : Fin r) : Fin (3*r+2) := ⟨3*j.val+2,by omega⟩

theorem vertex_cases {r : ℕ} (j : Fin (3*r+2)) :
    (∃ a s, j=edgeVertex a s) ∨ ∃ a, j=jointVertex a := by
  by_cases h : j.val%3 < 2
  · exact Or.inl ⟨⟨j.val/3,by omega⟩,⟨j.val%3,h⟩,Fin.ext (by dsimp [edgeVertex]; omega)⟩
  · exact Or.inr ⟨⟨j.val/3,by omega⟩,Fin.ext (by dsimp [jointVertex]; omega)⟩

theorem arrange {I V : Type*} {r : ℕ}
    (E : ((I × Fin (r+1)) × Fin 2) ↪ V) (z : (I × Fin r) ↪ V)
    (fresh : ∀ i j s k a, E ((i,j),s) ≠ z (k,a)) :
    ∃ R : (I × Fin (3*r+2)) ↪ V,
      (∀ i j s, R (i,edgeVertex j s)=E ((i,j),s)) ∧
      ∀ i j, R (i,jointVertex j)=z (i,j) := by
  let R (p : I × Fin (3*r+2)) := if h : p.2.val%3 < 2 then
    E ((p.1,⟨p.2.val/3,by omega⟩),⟨p.2.val%3,h⟩) else z (p.1,⟨p.2.val/3,by omega⟩)
  have at_edge (i j s) : R (i,edgeVertex j s)=E ((i,j),s) := by
    dsimp [R,edgeVertex]
    have rem : (3*j.val+s.val)%3=s.val := by omega
    simp only [rem,dif_pos s.isLt]
    congr 1
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Fin.ext; dsimp; omega
    · rfl
  have at_joint (i j) : R (i,jointVertex j)=z (i,j) := by
    dsimp [R,jointVertex]
    have rem : (3*j.val+2)%3=2 := by omega
    simp only [rem,lt_self_iff_false,dite_false]
    congr 1
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp; omega
  have inj : Function.Injective R := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    rcases vertex_cases j with ⟨a,s,rfl⟩|⟨a,rfl⟩ <;>
      rcases vertex_cases l with ⟨b,t,rfl⟩|⟨b,rfl⟩
    · rw [at_edge,at_edge] at eq
      exact congrArg (fun p : (I × Fin (r+1)) × Fin 2 => (p.1.1,edgeVertex p.1.2 p.2)) (E.injective eq)
    · rw [at_edge,at_joint] at eq
      exact (fresh i a s k b eq).elim
    · rw [at_joint,at_edge] at eq
      exact (fresh k b t i a eq.symm).elim
    · rw [at_joint,at_joint] at eq
      exact congrArg (fun p : I × Fin r => (p.1,jointVertex p.2)) (z.injective eq)
  exact ⟨⟨R,inj⟩,at_edge,at_joint⟩

def edgeIndex {r : ℕ} (j : Fin (r+1)) : Fin (3*r+1) := ⟨3*j.val,by omega⟩
def leftIndex {r : ℕ} (j : Fin r) : Fin (3*r+1) := ⟨3*j.val+1,by omega⟩
def rightIndex {r : ℕ} (j : Fin r) : Fin (3*r+1) := ⟨3*j.val+2,by omega⟩

theorem edge_cases {r : ℕ} (j : Fin (3*r+1)) :
    (∃ a, j=edgeIndex a) ∨ (∃ a, j=leftIndex a) ∨ ∃ a, j=rightIndex a := by
  by_cases h : j.val%3=0
  · exact Or.inl ⟨⟨j.val/3,by omega⟩,Fin.ext (by dsimp [edgeIndex]; omega)⟩
  by_cases h' : j.val%3=1
  · exact Or.inr (Or.inl ⟨⟨j.val/3,by omega⟩,Fin.ext (by dsimp [leftIndex]; omega)⟩)
  · exact Or.inr (Or.inr ⟨⟨j.val/3,by omega⟩,Fin.ext (by dsimp [rightIndex]; omega)⟩)

theorem colours {I V K : Type*} {r : ℕ} (c : V → V → K)
    (E : ((I × Fin (r+1)) × Fin 2) ↪ V) (z : (I × Fin r) ↪ V)
    (R : (I × Fin (3*r+2)) ↪ V)
    (at_edge : ∀ i j s, R (i,edgeVertex j s)=E ((i,j),s))
    (at_joint : ∀ i j, R (i,jointVertex j)=z (i,j)) :
    (∀ i j, c (R (i,(edgeIndex j).castSucc)) (R (i,(edgeIndex j).succ))=c (E ((i,j),0)) (E ((i,j),1))) ∧
    (∀ i j, c (R (i,(leftIndex j).castSucc)) (R (i,(leftIndex j).succ))=c (E ((i,j.castSucc),1)) (z (i,j))) ∧
    (∀ i j, c (R (i,(rightIndex j).castSucc)) (R (i,(rightIndex j).succ))=c (z (i,j)) (E ((i,j.succ),0))) := by
  have e0 (j : Fin (r+1)) : (edgeIndex j).castSucc=edgeVertex j 0 := Fin.ext (by simp [edgeIndex,edgeVertex])
  have e1 (j : Fin (r+1)) : (edgeIndex j).succ=edgeVertex j 1 := Fin.ext (by simp [edgeIndex,edgeVertex])
  have l0 (j : Fin r) : (leftIndex j).castSucc=edgeVertex j.castSucc 1 := Fin.ext (by simp [leftIndex,edgeVertex])
  have l1 (j : Fin r) : (leftIndex j).succ=jointVertex j := Fin.ext (by simp [leftIndex,jointVertex])
  have r0 (j : Fin r) : (rightIndex j).castSucc=jointVertex j := Fin.ext (by simp [rightIndex,jointVertex])
  have r1 (j : Fin r) : (rightIndex j).succ=edgeVertex j.succ 0 := Fin.ext (by simp [rightIndex,edgeVertex]; omega)
  exact ⟨fun i j => by rw [e0,e1,at_edge,at_edge],
    fun i j => by rw [l0,l1,at_edge,at_joint],fun i j => by rw [r0,r1,at_joint,at_edge]⟩

theorem rainbow {I K : Type*} {r : ℕ}
    (q : I × Fin (3*r+1) → K) (E : I × Fin (r+1) → K) (L H : I × Fin r → K)
    (at_edge : ∀ i j, q (i,edgeIndex j)=E (i,j))
    (at_left : ∀ i j, q (i,leftIndex j)=L (i,j))
    (at_right : ∀ i j, q (i,rightIndex j)=H (i,j))
    (ei : Function.Injective E) (li : Function.Injective L) (hi : Function.Injective H)
    (el : ∀ p s, E p ≠ L s) (eh : ∀ p s, E p ≠ H s) (lh : ∀ p s, L p ≠ H s) :
    Function.Injective q := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  rcases edge_cases j with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases edge_cases l with ⟨b,rfl⟩|⟨b,rfl⟩|⟨b,rfl⟩
  · rw [at_edge,at_edge] at eq
    exact congrArg (fun p : I × Fin (r+1) => (p.1,edgeIndex p.2)) (ei eq)
  · rw [at_edge,at_left] at eq
    exact (el (i,a) (k,b) eq).elim
  · rw [at_edge,at_right] at eq
    exact (eh (i,a) (k,b) eq).elim
  · rw [at_left,at_edge] at eq
    exact (el (k,b) (i,a) eq.symm).elim
  · rw [at_left,at_left] at eq
    exact congrArg (fun p : I × Fin r => (p.1,leftIndex p.2)) (li eq)
  · rw [at_left,at_right] at eq
    exact (lh (i,a) (k,b) eq).elim
  · rw [at_right,at_edge] at eq
    exact (eh (k,b) (i,a) eq.symm).elim
  · rw [at_right,at_left] at eq
    exact (lh (k,b) (i,a) eq.symm).elim
  · rw [at_right,at_right] at eq
    exact congrArg (fun p : I × Fin r => (p.1,rightIndex p.2)) (hi eq)

end KotzigLayeredPaths
