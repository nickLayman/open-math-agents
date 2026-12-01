import research.KotzigIndexedMatching
import research.KotzigLayeredCore

/-! # Obtain rainbow core paths from uniform near-perfect matching reservoirs -/
namespace KotzigMatchingCore
open Finset KotzigRandomSwitcher

theorem paths {n l m q δ : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (hn : 0 < n) (E : ((Fin (l+1) × J) × Fin 2) ↪ Fin (2*n+1))
    (X : Finset (Fin (2*n+1))) (W : Fin l → Finset (Fin (2*n+1)))
    (B : Finset (Fin n)) (C : Fin l × Fin 2 → Finset (Fin n))
    (inside : ∀ j x s, E ((j,x),s) ∈ X)
    (fresh : ∀ j, Disjoint X (W j))
    (small : ∀ j, (W j).card ≤ Fintype.card J+δ)
    (apart : Pairwise (fun j k => Disjoint (W j) (W k)))
    (room : m+l*(3*δ) ≤ Fintype.card J) (cap : Fintype.card J ≤ q)
    (ready : ∀ j s, KotzigFinishingLaw.middle hn (W j) (C (j,s)) q δ)
    (erain : Function.Injective (fun p : Fin (l+1) × J => nd n hn (E (p,0)) (E (p,1))))
    (ep : ∀ j x, nd n hn (E ((j,x),0)) (E ((j,x),1)) ∈ B)
    (bc : Disjoint B (univ.biUnion C))
    (cc : Pairwise (fun p q => Disjoint (C p) (C q))) :
    ∃ R : (Fin m × Fin (3*l+2)) ↪ Fin (2*n+1),
      (∀ i j, R (i,j) ∈ X ∪ univ.biUnion W) ∧
      Function.Injective (fun p : Fin m × Fin (3*l+1) => nd n hn (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) ∧
      ∀ i (j : Fin (3*l+1)), nd n hn (R (i,j.castSucc)) (R (i,j.succ)) ∈ B ∪ univ.biUnion C := by
  classical
  let x (j : Fin l) : J ↪ Fin (2*n+1) := ⟨fun a => E ((j.castSucc,a),1),by
    intro a b eq
    exact congrArg (fun p => p.1.2) (E.injective eq)⟩
  let y (j : Fin l) : J ↪ Fin (2*n+1) := ⟨fun a => E ((j.succ,a),0),by
    intro a b eq
    exact congrArg (fun p => p.1.2) (E.injective eq)⟩
  have xf (j) : Disjoint (univ.image (x j)) (W j) := by
    apply (fresh j).mono_left
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    exact inside _ a _
  have yf (j) : Disjoint (univ.image (y j)) (W j) := by
    apply (fresh j).mono_left
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    exact inside _ a _
  have left (j) := KotzigIndexedMatching.middle hn (W j) (C (j,0)) q δ (ready j 0) (x j) (xf j) cap
  have right (j) := KotzigIndexedMatching.middle hn (W j) (C (j,1)) q δ (ready j 1) (y j) (yf j) cap
  choose S f sl sf lr lp using left
  choose T g tl sg hr hp using right
  let L := univ.biUnion (fun j => C (j,0))
  let H := univ.biUnion (fun j => C (j,1))
  have lc (j) : C (j,0) ⊆ L := subset_biUnion_of_mem (fun j => C (j,0)) (mem_univ j)
  have hc (j) : C (j,1) ⊆ H := subset_biUnion_of_mem (fun j => C (j,1)) (mem_univ j)
  have lC : L ⊆ univ.biUnion C := by
    intro d hd
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hd
    exact mem_biUnion.mpr ⟨(j,0),mem_univ _,h⟩
  have hC : H ⊆ univ.biUnion C := by
    intro d hd
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hd
    exact mem_biUnion.mpr ⟨(j,1),mem_univ _,h⟩
  have lh : Disjoint L H := by
    apply disjoint_left.mpr
    intro d dl dh
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp dl
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp dh
    exact disjoint_left.mp (cc (by intro eq; have := congrArg (fun p => p.2.val) eq; simp at this)) hj hk
  have lrain j (s : S j) k (t : S k)
      (eq : nd n hn (E ((j.castSucc,s),1)) (f j s)=nd n hn (E ((k.castSucc,t),1)) (f k t)) :
      j=k ∧ (s:J)=t := by
    by_cases jk : j=k
    · subst k
      exact ⟨rfl,congrArg Subtype.val (lr j eq)⟩
    · exact (disjoint_left.mp (cc (fun h => jk (congrArg Prod.fst h))) (lp j s) (eq.symm ▸ lp k t)).elim
  have hrain j (s : T j) k (t : T k)
      (eq : nd n hn (g j s) (E ((j.succ,s),0))=nd n hn (g k t) (E ((k.succ,t),0))) :
      j=k ∧ (s:J)=t := by
    rw [nd_symm hn (g j s),nd_symm hn (g k t)] at eq
    by_cases jk : j=k
    · subst k
      exact ⟨rfl,congrArg Subtype.val (hr j eq)⟩
    · exact (disjoint_left.mp (cc (fun h => jk (congrArg Prod.fst h))) (hp j s) (eq.symm ▸ hp k t)).elim
  obtain ⟨R,vertices,rain,colours⟩ := KotzigLayeredCore.paths (nd n hn) E X S T W f g B L H
    inside fresh sf sg small sl tl apart room erain lrain hrain ep (fun j s => lc j (lp j s))
    (fun j s => by rw [nd_symm]; exact hc j (hp j s)) (bc.mono_right lC) (bc.mono_right hC) lh
  refine ⟨R,vertices,rain,?_⟩
  intro i j
  rcases mem_union.mp (colours i j) with h|h
  · rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (lC h)
  · exact mem_union_right _ (hC h)

end KotzigMatchingCore
