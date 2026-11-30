import research.KotzigPathReservoirPacking
import research.KotzigPalette

/-! # Select compatible paths from a family of absorbers -/
namespace KotzigPathDistribution
open Finset KotzigRandomSwitcher KotzigPathAbsorberPack

theorem support {V : Type*} [DecidableEq V] (P : Fin 696 → V) (u v : V) (S : Finset V)
    (first : P 0=u) (last : P 695=v)
    (inside : ∀ i : Fin 694, P i.castSucc.succ ∈ S) :
    univ.image P ⊆ {u,v} ∪ S := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  by_cases zero : j=0
  · simp [zero,first]
  by_cases end' : j=695
  · simp [end',last]
  have lo : 0 < j.val := by omega
  have hi : j.val < 695 := by
    have : j.val ≠ 695 := fun e => end' (Fin.ext e)
    omega
  let i : Fin 694 := ⟨j.val-1,by omega⟩
  have eq : i.castSucc.succ=j := Fin.ext (by dsimp [i]; omega)
  exact mem_union_right _ (eq ▸ inside i)

theorem select {n m : ℕ} (hn : 0 < n) (u v : Fin m → Fin (2*n+1))
    (c : Fin m → Fin 100 ↪ Fin n) (G : Fin m → Witness n)
    (works : ∀ i, (G i).Works hn (u i) (v i) (c i))
    (D : Finset (Fin n)) (clean : ∀ i, Disjoint (G i).palette D)
    (apart : Pairwise (fun i j => Disjoint (G i).palette (G j).palette))
    (sel : Fin m ↪ Fin n) (choice : ∀ i, sel i ∈ univ.image (c i))
    (reserved : ∀ i, sel i ∈ D) :
    ∃ P : Fin m → Fin 696 → Fin (2*n+1),
      (∀ i, Function.Injective (P i) ∧ P i 0=u i ∧ P i 695=v i ∧
        (∀ j : Fin 694, P i j.castSucc.succ ∈ (G i).vertices) ∧
        Function.Injective (fun j : Fin 695 => nd n hn (P i j.castSucc) (P i j.succ))) ∧
      Pairwise (fun i j =>
        Disjoint (univ.image (fun s : Fin 695 => nd n hn (P i s.castSucc) (P i s.succ)))
          (univ.image (fun s : Fin 695 => nd n hn (P j s.castSucc) (P j s.succ)))) ∧
      univ.biUnion (fun i => univ.image (fun j : Fin 695 => nd n hn (P i j.castSucc) (P i j.succ))) =
        (univ.biUnion (fun i => (G i).palette)) ∪ univ.image sel := by
  classical
  have exists_path (i) : ∃ P : Fin 696 → Fin (2*n+1), Function.Injective P ∧
      P 0=u i ∧ P 695=v i ∧ (∀ j : Fin 694, P j.castSucc.succ ∈ (G i).vertices) ∧
      Function.Injective (fun j : Fin 695 => nd n hn (P j.castSucc) (P j.succ)) ∧
      univ.image (fun j : Fin 695 => nd n hn (P j.castSucc) (P j.succ)) =
        insert (sel i) (G i).palette := by
    obtain ⟨j,_,eq⟩ := mem_image.mp (choice i)
    obtain ⟨P,inj,first,last,inside,rainbow,colours⟩ := (works i).paths j
    rw [eq] at colours
    exact ⟨P,inj,first,last,inside,rainbow,colours⟩
  choose P ok using exists_path
  refine ⟨P,fun i => ⟨(ok i).1,(ok i).2.1,(ok i).2.2.1,(ok i).2.2.2.1,
    (ok i).2.2.2.2.1⟩,?_,?_⟩
  · intro i j ne
    rw [(ok i).2.2.2.2.2,(ok j).2.2.2.2.2]
    apply disjoint_left.mpr
    intro d di dj
    rcases mem_insert.mp di with ei|ai <;> rcases mem_insert.mp dj with ej|aj
    · exact ne (sel.injective (ei.symm.trans ej))
    · exact disjoint_left.mp (clean j) aj (ei ▸ reserved i)
    · exact disjoint_left.mp (clean i) ai (ej ▸ reserved j)
    · exact disjoint_left.mp (apart ne) ai aj
  · simp_rw [(fun i => (ok i).2.2.2.2.2)]
    ext d
    simp only [mem_biUnion,mem_insert,mem_union,mem_image,mem_univ,true_and]
    grind

theorem vertices_apart {V : Type*} [DecidableEq V] {m : ℕ}
    (u v : Fin m → V) (S : Fin m → Finset V) (X : Finset V)
    (P : Fin m → Fin 696 → V) (first : ∀ i, P i 0=u i) (last : ∀ i, P i 695=v i)
    (inside : ∀ i (j : Fin 694), P i j.castSucc.succ ∈ S i)
    (endpoints : ∀ i, {u i,v i} ⊆ X)
    (distinct : Pairwise (fun i j => Disjoint ({u i,v i} : Finset V) {u j,v j}))
    (fresh : ∀ i, Disjoint (S i) X) (apart : Pairwise (fun i j => Disjoint (S i) (S j))) :
    Pairwise (fun i j => Disjoint (univ.image (P i)) (univ.image (P j))) := by
  intro i j ne
  apply Disjoint.mono (support (P i) _ _ _ (first i) (last i) (inside i))
    (support (P j) _ _ _ (first j) (last j) (inside j))
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨distinct ne,
    ((fresh j).mono_right (endpoints i)).symm⟩,
    disjoint_union_right.mpr ⟨(fresh i).mono_right (endpoints j),apart ne⟩⟩

def Paths {n m : ℕ} (hn : 0 < n) (u v : Fin m → Fin (2*n+1))
    (V : Finset (Fin (2*n+1))) (C : Finset (Fin n)) : Prop :=
  ∃ P : Fin m → Fin 696 → Fin (2*n+1),
    (∀ i, Function.Injective (P i) ∧ P i 0=u i ∧ P i 695=v i ∧
      (∀ j : Fin 694, P i j.castSucc.succ ∈ V) ∧
      Function.Injective (fun j : Fin 695 => nd n hn (P i j.castSucc) (P i j.succ))) ∧
    Pairwise (fun i j => Disjoint (univ.image (P i)) (univ.image (P j))) ∧
    Pairwise (fun i j =>
      Disjoint (univ.image (fun s : Fin 695 => nd n hn (P i s.castSucc) (P i s.succ)))
        (univ.image (fun s : Fin 695 => nd n hn (P j s.castSucc) (P j s.succ)))) ∧
    univ.biUnion (fun i => univ.image (fun j : Fin 695 => nd n hn (P i j.castSucc) (P i j.succ)))=C

end KotzigPathDistribution
