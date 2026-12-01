import research.KotzigGroupedPaths
import research.KotzigDistributivePathAbsorber
import research.KotzigGroupedJunctions

/-! # A simultaneous family of long distributive path absorbers -/
namespace KotzigLongPathAbsorber
open Finset KotzigReservoir KotzigCoupling KotzigRandomPathAbsorber KotzigRandomSwitcher

theorem family {n h k b t : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 0 < n) (large : 100 ≤ n) (hh : 0 < h)
    (w : Fin n ⊕ Fin (2*n+1) → Bool) (good : Good hn b w)
    (a : (I × Fin (t+1)) ↪ Fin (2*n+1)) (e : I × Fin t ≃ Fin (3*h))
    (D C : Finset (Fin n)) (dpool : D ⊆ rainbowPool w) (dis : Disjoint D C)
    (size : D.card+k=3*h) (ks : k ≤ C.card) (cs : C.card ≤ h)
    (room : Fintype.card I*(t+1)+(D ∪ C).card+2194*(3*h) ≤ b) :
    ∃ U A, U ⊆ bitSet (fun x => w (.inr x)) ∧ Disjoint U (univ.image a) ∧
      U.card ≤ 1500*(3*h) ∧ A ⊆ rainbowPool w ∧ Disjoint A C ∧ A.card=695*(3*h)-k ∧
      ∀ F ⊆ C, F.card=k → ∃ R : I → Fin (695*t+1) → Fin (2*n+1),
        (∀ i, Function.Injective (R i) ∧ R i 0=a (i,0) ∧
          R i (Fin.last (695*t))=a (i,Fin.last t) ∧
          (∀ j, R i j ∈ univ.image (fun s => a (i,s)) ∪ U) ∧
          Function.Injective (fun j : Fin (695*t) => nd n hn (R i j.castSucc) (R i j.succ))) ∧
        Pairwise (fun i j => Disjoint (univ.image (R i)) (univ.image (R j))) ∧
        Pairwise (fun i j =>
          Disjoint (univ.image (fun s : Fin (695*t) => nd n hn (R i s.castSucc) (R i s.succ)))
            (univ.image (fun s : Fin (695*t) => nd n hn (R j s.castSucc) (R j s.succ)))) ∧
        univ.biUnion (fun i => univ.image
          (fun j : Fin (695*t) => nd n hn (R i j.castSucc) (R i j.succ)))=A ∪ F := by
  classical
  have uv (j : Fin (3*h)) : a ((e.symm j).1,(e.symm j).2.castSucc) ≠
      a ((e.symm j).1,(e.symm j).2.succ) := by
    intro eq
    have val := congrArg (fun z => z.2.val) (a.injective eq)
    simp only [Fin.val_castSucc,Fin.val_succ] at val
    omega
  have cap : (univ.image a).card+(D ∪ C).card+2194*(3*h) ≤ b := by
    simpa [card_image_of_injective _ a.injective] using room
  obtain ⟨U,A,up,uf,us,ap,af,ac,paths⟩ := KotzigDistributivePathAbsorber.absorber
    hn large hh w good _ _ uv (univ.image a) D C dpool dis size ks cs cap
  exact ⟨U,A,up,uf,us,ap,af,ac,fun F fc fs =>
    KotzigGroupedPaths.family hn a e U (A ∪ F) uf (paths F fc fs)⟩

theorem with_junctions {n h k b r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 0 < n) (large : 100 ≤ n) (hh : 0 < h)
    (w : Fin n ⊕ Fin (2*n+1) → Bool) (good : Good hn b w)
    (ends : (I × Fin 2) ↪ Fin (2*n+1)) (pieces : Fintype.card I*(r+1)=3*h)
    (D C : Finset (Fin n)) (dpool : D ⊆ rainbowPool w) (dis : Disjoint D C)
    (size : D.card+k=3*h) (ks : k ≤ C.card) (cs : C.card ≤ h)
    (vertices : Fintype.card I*(r+2) ≤ (bitSet (fun x => w (.inr x))).card)
    (room : Fintype.card I*(r+2)+(D ∪ C).card+2194*(3*h) ≤ b) :
    ∃ A, A ⊆ rainbowPool w ∧ Disjoint A C ∧ A.card=695*(3*h)-k ∧
      ∀ F ⊆ C, F.card=k → ∃ R : I → Fin (695*(r+1)+1) → Fin (2*n+1),
        (∀ i, Function.Injective (R i) ∧ R i 0=ends (i,0) ∧
          R i (Fin.last (695*(r+1)))=ends (i,1) ∧
          (∀ j, j ≠ 0 → j ≠ Fin.last (695*(r+1)) → R i j ∈ bitSet (fun x => w (.inr x))) ∧
          Function.Injective (fun j : Fin (695*(r+1)) => nd n hn (R i j.castSucc) (R i j.succ))) ∧
        Pairwise (fun i j => Disjoint (univ.image (R i)) (univ.image (R j))) ∧
        Pairwise (fun i j =>
          Disjoint (univ.image (fun s : Fin (695*(r+1)) => nd n hn (R i s.castSucc) (R i s.succ)))
            (univ.image (fun s : Fin (695*(r+1)) => nd n hn (R j s.castSucc) (R j s.succ)))) ∧
        univ.biUnion (fun i => univ.image
          (fun j : Fin (695*(r+1)) => nd n hn (R i j.castSucc) (R i j.succ)))=A ∪ F := by
  classical
  obtain ⟨a,first,last,_,cover⟩ := KotzigGroupedJunctions.choose r ends
    (bitSet (fun x => w (.inr x))) vertices
  let e : I × Fin (r+1) ≃ Fin (3*h) := Fintype.equivOfCardEq (by simpa using pieces)
  obtain ⟨U,A,up,_,_,ap,af,ac,paths⟩ := family hn large hh w good a e D C dpool dis size ks cs
    (by simpa [Nat.add_assoc] using room)
  refine ⟨A,ap,af,ac,?_⟩
  intro F fc fs
  obtain ⟨R,ok,va,ca,colours⟩ := paths F fc fs
  refine ⟨R,?_,va,ca,colours⟩
  intro i
  have start : R i 0=ends (i,0) := (ok i).2.1.trans (first i)
  have finish : R i (Fin.last (695*(r+1)))=ends (i,1) := (ok i).2.2.1.trans (last i)
  refine ⟨(ok i).1,start,finish,?_,(ok i).2.2.2.2⟩
  intro j notFirst notLast
  rcases mem_union.mp ((ok i).2.2.2.1 j) with hj|hj
  · obtain ⟨s,_,eq⟩ := mem_image.mp hj
    rcases cover i s with h|h|h
    · exact (notFirst ((ok i).1 (eq.symm.trans (h.trans start.symm)))).elim
    · exact (notLast ((ok i).1 (eq.symm.trans (h.trans finish.symm)))).elim
    · exact eq ▸ h
  · exact up hj

end KotzigLongPathAbsorber
