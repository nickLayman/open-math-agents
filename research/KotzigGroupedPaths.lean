import research.KotzigPathDistribution

/-! # Group a simultaneous absorber family into disjoint long paths -/
namespace KotzigGroupedPaths
open Finset KotzigPathDistribution KotzigRandomSwitcher

theorem groups_disjoint {I J A : Type*} [Fintype J] [DecidableEq A]
    (S : I × J → Finset A) (apart : Pairwise (fun i j => Disjoint (S i) (S j))) :
    Pairwise (fun i j => Disjoint (univ.biUnion (fun s => S (i,s)))
      (univ.biUnion (fun s => S (j,s)))) := by
  intro i j ne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨s,_,hs⟩ := mem_biUnion.mp hx
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (apart (fun eq => ne (congrArg Prod.fst eq))) hs ht

theorem family {n m t : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 0 < n) (a : (I × Fin (t+1)) ↪ Fin (2*n+1)) (e : I × Fin t ≃ Fin m)
    (V : Finset (Fin (2*n+1))) (C : Finset (Fin n)) (fresh : Disjoint V (univ.image a))
    (paths : Paths hn (fun j => a ((e.symm j).1,(e.symm j).2.castSucc))
      (fun j => a ((e.symm j).1,(e.symm j).2.succ)) V C) :
    ∃ R : I → Fin (695*t+1) → Fin (2*n+1),
      (∀ i, Function.Injective (R i) ∧ R i 0=a (i,0) ∧
        R i (Fin.last (695*t))=a (i,Fin.last t) ∧
        (∀ j, R i j ∈ univ.image (fun s => a (i,s)) ∪ V) ∧
        Function.Injective (fun j : Fin (695*t) => nd n hn (R i j.castSucc) (R i j.succ))) ∧
      Pairwise (fun i j => Disjoint (univ.image (R i)) (univ.image (R j))) ∧
      Pairwise (fun i j =>
        Disjoint (univ.image (fun s : Fin (695*t) => nd n hn (R i s.castSucc) (R i s.succ)))
          (univ.image (fun s : Fin (695*t) => nd n hn (R j s.castSucc) (R j s.succ)))) ∧
      univ.biUnion (fun i => univ.image
        (fun j : Fin (695*t) => nd n hn (R i j.castSucc) (R i j.succ)))=C := by
  classical
  obtain ⟨P,ok,apart,palettes,colours⟩ := paths
  let Q (j : I × Fin t) := P (e j)
  let W (j : I × Fin t) := univ.image (fun s : Fin 694 => Q j s.castSucc.succ)
  let B (j : I × Fin t) := univ.image (fun s : Fin 695 => nd n hn (Q j s.castSucc) (Q j s.succ))
  let J (i : I) := univ.image (fun s : Fin (t+1) => a (i,s))
  let U (i : I) := univ.biUnion (fun j : Fin t => W (i,j))
  let D (i : I) := univ.biUnion (fun j : Fin t => B (i,j))
  have wsub (j) : W j ⊆ V := by
    intro x hx
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    exact (ok (e j)).2.2.2.1 s
  have usub (i) : U i ⊆ V := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact wsub (i,j) hj
  have jsub (i) : J i ⊆ univ.image a := by
    intro x hx
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem a (mem_univ (i,s))
  have wa : Pairwise (fun i j => Disjoint (W i) (W j)) := by
    intro i j ne
    exact apart (fun eq => ne (e.injective eq))
  have ba : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j ne
    exact palettes (fun eq => ne (e.injective eq))
  have one (i : I) : ∃ R : Fin (695*t+1) → Fin (2*n+1),
      Function.Injective R ∧ R 0=a (i,0) ∧ R (Fin.last (695*t))=a (i,Fin.last t) ∧
      (∀ j, R j ∈ J i ∪ U i) ∧
      Function.Injective (fun j : Fin (695*t) => nd n hn (R j.castSucc) (R j.succ)) ∧
      univ.image (fun j : Fin (695*t) => nd n hn (R j.castSucc) (R j.succ))=D i := by
    let ai : Fin (t+1) ↪ Fin (2*n+1) := ⟨fun s => a (i,s),fun s r eq =>
      congrArg Prod.snd (a.injective eq)⟩
    have first (j : Fin t) : Q (i,j) 0=ai j.castSucc := by
      change P (e (i,j)) 0=a (i,j.castSucc)
      simpa using (ok (e (i,j))).2.1
    have last (j : Fin t) : Q (i,j) 695=ai j.succ := by
      change P (e (i,j)) 695=a (i,j.succ)
      simpa using (ok (e (i,j))).2.2.1
    exact KotzigPathChain.chain (nd n hn) 695 t ai (fun j => Q (i,j)) (fun j => W (i,j))
      (fun j => (ok (e (i,j))).1) first last
      (by
        intro j s
        have h := support (Q (i,j)) _ _ (W (i,j)) (first j) (last j)
          (fun r => mem_image_of_mem _ (mem_univ r)) (mem_image_of_mem _ (mem_univ s))
        simpa only [mem_union,mem_insert,mem_singleton,or_assoc] using h)
      (fun j => fresh.mono (wsub (i,j)) (jsub i))
      (fun j r ne => wa (fun eq => ne (congrArg Prod.snd eq)))
      (fun j => (ok (e (i,j))).2.2.2.2)
      (fun j r ne => ba (fun eq => ne (congrArg Prod.snd eq)))
  choose R works using one
  have disJ : Pairwise (fun i j => Disjoint (J i) (J j)) := by
    intro i j ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨s,_,hs⟩ := mem_image.mp hx
    obtain ⟨r,_,hr⟩ := mem_image.mp hy
    exact ne (congrArg Prod.fst (a.injective (hs.trans hr.symm)))
  have disU : Pairwise (fun i j => Disjoint (U i) (U j)) := groups_disjoint W wa
  have disD : Pairwise (fun i j => Disjoint (D i) (D j)) := groups_disjoint B ba
  refine ⟨R,?_,?_,?_,?_⟩
  · intro i
    refine ⟨(works i).1,(works i).2.1,(works i).2.2.1,?_,(works i).2.2.2.2.1⟩
    intro j
    exact union_subset_union_right (usub i) ((works i).2.2.2.1 j)
  · intro i j ne
    have sep : Disjoint (J i ∪ U i) (J j ∪ U j) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨disJ ne,
        (fresh.mono (usub j) (jsub i)).symm⟩,
        disjoint_union_right.mpr ⟨fresh.mono (usub i) (jsub j),disU ne⟩⟩
    apply sep.mono
    · intro x hx
      obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      exact (works i).2.2.2.1 s
    · intro x hx
      obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      exact (works j).2.2.2.1 s
  · intro i j ne
    rw [(works i).2.2.2.2.2,(works j).2.2.2.2.2]
    exact disD ne
  · simp_rw [(fun i => (works i).2.2.2.2.2)]
    rw [← colours]
    ext d
    simp only [D,B,Q,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨i,j,h⟩
      exact ⟨e (i,j),h⟩
    · rintro ⟨j,h⟩
      refine ⟨(e.symm j).1,(e.symm j).2,?_⟩
      simpa using h

end KotzigGroupedPaths
