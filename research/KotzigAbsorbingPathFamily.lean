import research.KotzigLongPathAbsorber
import research.KotzigRainbowPathFamily

/-! # An exact absorbing family with its palette chosen in advance -/
namespace KotzigAbsorbingPathFamily
open Finset KotzigReservoir KotzigCoupling KotzigRandomPathAbsorber KotzigRandomSwitcher
  KotzigRainbowPathFamily

theorem choose {n h t b r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 0 < n) (large : 100 ≤ n) (hh : 0 < h)
    (w : Fin n ⊕ Fin (2*n+1) → Bool) (good : Good hn b w)
    (ends : (I × Fin 2) ↪ Fin (2*n+1)) (pieces : Fintype.card I*(r+1)=3*h)
    (C : Finset (Fin n)) (dis : Disjoint (rainbowPool w) C)
    (ts : t ≤ C.card) (cs : C.card ≤ h)
    (colours : 3*h-t ≤ (rainbowPool w).card)
    (vertices : Fintype.card I*(r+2) ≤ (bitSet (fun x => w (.inr x))).card)
    (room : Fintype.card I*(r+2)+4*h+2194*(3*h) ≤ b) :
    ∃ A, A ⊆ rainbowPool w ∧ Disjoint A C ∧ A.card+t=Fintype.card I*(695*(r+1)) ∧
      ∀ F ⊆ C, F.card=t →
        ∃ P : Family (nd n hn) (fun i => ends (i,0)) (fun i => ends (i,1))
          (bitSet (fun x => w (.inr x))) (695*(r+1)), P.palette=A ∪ F := by
  classical
  obtain ⟨D,dp,dc⟩ := exists_subset_card_eq colours
  have size : D.card+t=3*h := by omega
  have cap : (D ∪ C).card ≤ 4*h := by
    have bound := card_union_le D C
    omega
  obtain ⟨A,ap,ac,asize,paths⟩ := KotzigLongPathAbsorber.with_junctions hn large hh w good
    ends pieces D C dp (dis.mono_left dp) size ts cs vertices (by omega)
  have count : Fintype.card I*(695*(r+1))=695*(3*h) := by rw [← pieces]; ring
  refine ⟨A,ap,ac,?_,?_⟩
  · rw [count,asize]
    omega
  · intro F fc fs
    obtain ⟨R,ok,va,ca,palette⟩ := paths F fc fs
    obtain ⟨P,pc⟩ := of_separate (nd n hn) _ _ _ R ok va ca
    exact ⟨P,pc.trans palette⟩

end KotzigAbsorbingPathFamily
