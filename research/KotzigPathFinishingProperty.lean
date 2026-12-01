import research.KotzigPathStageAssembly
import research.KotzigPathStageCounts

/-! # An exact path-finishing property uniform over endpoints and palettes -/
namespace KotzigPathFinishingProperty
open Finset KotzigReservoir KotzigCoupling KotzigCyclicPrescribed KotzigRainbowPathFamily
  KotzigPathStageCounts

def Separated {n : ℕ} (V : Finset (Host n)) (D : Finset (Fin n))
    (w₁ w₂ w₃ : Fin n ⊕ Host n → Bool) : Prop :=
  Disjoint V (bitSet (fun x => w₁ (.inr x))) ∧ Disjoint D (rainbowPool w₁) ∧
    Disjoint (D ∪ rainbowPool w₁) (rainbowPool w₂ ∪ rainbowPool w₃) ∧
    Disjoint (rainbowPool w₂) (rainbowPool w₃) ∧
    Disjoint (V ∪ bitSet (fun x => w₁ (.inr x))) (bitSet (fun x => w₂ (.inr x))) ∧
    Disjoint (V ∪ bitSet (fun x => w₁ (.inr x)) ∪ bitSet (fun x => w₂ (.inr x)))
      (bitSet (fun x => w₃ (.inr x)))

def Finishes {n : ℕ} (hn : 0 < n) (m₁ m₂ m₃ k : ℕ)
    (V : Finset (Host n)) (D : Finset (Fin n)) (w₁ w₂ w₃ : Fin n ⊕ Host n → Bool) : Prop :=
  ∀ ends : (((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) × Fin 2) ↪ Host n,
    Disjoint (V ∪ bitSet (fun x => w₁ (.inr x)) ∪ bitSet (fun x => w₂ (.inr x)) ∪
      bitSet (fun x => w₃ (.inr x))) (univ.image ends) →
    ∀ T : Finset (Fin n), D ∪ rainbowPool w₁ ∪ rainbowPool w₂ ∪ rainbowPool w₃ ⊆ T →
    T.card=(m₁+m₂+m₃)*k →
    ∃ P : Family (KotzigRandomSwitcher.nd n hn) (fun i => ends (i,0)) (fun i => ends (i,1))
      (V ∪ bitSet (fun x => w₁ (.inr x)) ∪ bitSet (fun x => w₂ (.inr x)) ∪
        bitSet (fun x => w₃ (.inr x))) k, P.palette=T

theorem of_stages {n m₁ m₃ k s h : ℕ} (hn : 0 < n) (large : 24 ≤ k) (slack : k ≤ s)
    (res : k%12=7) (dvd : 695 ∣ k)
    (V : Finset (Host n)) (D : Finset (Fin n)) (w₁ w₂ w₃ : Fin n ⊕ Host n → Bool)
    (first : KotzigAlmostCoverUniform.Coverable hn m₁ s ((k-7)/3) V D w₁)
    (second : KotzigSmallCoverUniform.Coverable hn (smallCount s k) ((k-3)/4) s w₂)
    (third : KotzigAbsorbingUniform.Absorbs hn m₃ (k/695-1) h w₃)
    (ce : Disjoint (D ∪ rainbowPool w₁) (rainbowPool w₂ ∪ rainbowPool w₃))
    (be : Disjoint (rainbowPool w₂) (rainbowPool w₃))
    (uw : Disjoint (V ∪ bitSet (fun x => w₁ (.inr x))) (bitSet (fun x => w₂ (.inr x))))
    (uwz : Disjoint (V ∪ bitSet (fun x => w₁ (.inr x)) ∪ bitSet (fun x => w₂ (.inr x)))
      (bitSet (fun x => w₃ (.inr x))))
    (lower : 5*s ≤ (rainbowPool w₂).card) (upper : (rainbowPool w₂).card ≤ h) :
    Finishes hn m₁ (smallCount s k) m₃ k V D w₁ w₂ w₃ := by
  intro ends fresh T contains total
  let t := (rainbowPool w₂).card+s-smallCount s k*k
  obtain ⟨balance,ts,_,_⟩ := leftover (rainbowPool w₂).card s k large slack res lower
  have ct : D ∪ rainbowPool w₁ ⊆ T := (subset_union_left.trans subset_union_left).trans contains
  have bt : rainbowPool w₂ ⊆ T := (subset_union_right.trans subset_union_left).trans contains
  have et : rainbowPool w₃ ⊆ T := subset_union_right.trans contains
  exact KotzigPathStageAssembly.finish (t:=t) hn res dvd V D w₁ w₂ w₃ first second third ends T
    ct bt et ce be uw uwz fresh total balance ts upper

end KotzigPathFinishingProperty
