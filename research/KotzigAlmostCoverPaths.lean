import research.KotzigMatchingCore
import research.KotzigPrescribedEdges
import research.KotzigPathEndConnections

/-! # Finite almost-covering by paths from matching and connector reservoirs -/
namespace KotzigAlmostCoverPaths
open Finset KotzigRandomSwitcher

theorem cover {n l m q δ b : ℕ} (hn : 0 < n)
    (ends : (Fin m × Fin 2) ↪ Fin (2*n+1))
    (X V₀ : Finset (Fin (2*n+1))) (W : Fin l → Finset (Fin (2*n+1)))
    (B D : Finset (Fin n)) (C : Fin l × Fin 2 → Finset (Fin n))
    (capacity : (l+1)*q ≤ B.card)
    (replete : ∀ d ∈ B, 8*((l+1)*q) < (edges (nd n hn) X X d).card)
    (xw : ∀ j, Disjoint X (W j))
    (small : ∀ j, (W j).card ≤ q+δ)
    (apart : Pairwise (fun j k => Disjoint (W j) (W k)))
    (room : m+l*(3*δ) ≤ q)
    (ready : ∀ j s, KotzigFinishingLaw.middle hn (W j) (C (j,s)) q δ)
    (bc : Disjoint B (univ.biUnion C))
    (cc : Pairwise (fun p q => Disjoint (C p) (C q)))
    (fresh : Disjoint (X ∪ univ.biUnion W) (univ.image ends))
    (vw : Disjoint (X ∪ univ.biUnion W) V₀)
    (cd : Disjoint (B ∪ univ.biUnion C) D)
    (robust : KotzigShortConnections.Robust hn (D.disjSum V₀) b)
    (connectors : 14*m ≤ b) :
    ∃ R : (Fin m × Fin (3*l+7+1)) ↪ Fin (2*n+1),
      (∀ i, R (i,0)=ends (i,0)) ∧ (∀ i, R (i,Fin.last (3*l+7))=ends (i,1)) ∧
      (∀ i (j : Fin (3*l+7+1)), j ≠ 0 → j ≠ Fin.last (3*l+7) → R (i,j) ∈ X ∪ univ.biUnion W ∪ V₀) ∧
      Function.Injective (fun p : Fin m × Fin (3*l+7) => nd n hn (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) ∧
      ∀ i (j : Fin (3*l+7)), nd n hn (R (i,j.castSucc)) (R (i,j.succ)) ∈ B ∪ univ.biUnion C ∪ D := by
  classical
  obtain ⟨f⟩ : Nonempty ((Fin (l+1) × Fin q) ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by simpa using capacity)
  let c : (Fin (l+1) × Fin q) ↪ Fin n := f.trans (Function.Embedding.subtype _)
  have cp (p) : c p ∈ B := (f p).property
  obtain ⟨E,inside,shade⟩ := KotzigPrescribedEdges.choose (nd n hn) (nd_symm hn) (nd_two hn) c X ∅
    (fun p => by simpa [mul_assoc,mul_comm,mul_left_comm] using replete (c p) (cp p))
  have ep (j x s) : E ((j,x),s) ∈ X := (mem_sdiff.mp (inside (j,x) s)).1
  have er : Function.Injective (fun p : Fin (l+1) × Fin q => nd n hn (E (p,0)) (E (p,1))) := by
    intro p q eq
    apply c.injective
    simpa only [shade] using eq
  obtain ⟨Q,vertices,rain,palette⟩ := KotzigMatchingCore.paths (q:=q) (δ:=δ) hn E X W B C ep xw
    (by simpa using small) apart (by simpa using room) (by simp) ready er
    (fun j x => (shade (j,x)).symm ▸ cp (j,x)) bc cc
  have attached := KotzigPathEndConnections.attach hn (show 0 < 3*l+1 by omega) ends Q
    (X ∪ univ.biUnion W) V₀ (B ∪ univ.biUnion C) D b vertices fresh vw rain palette cd robust
    (by simpa [mul_assoc,mul_comm,mul_left_comm] using connectors)
  have length : 3+(3*l+1)+3=3*l+7 := by omega
  exact length ▸ attached

end KotzigAlmostCoverPaths
