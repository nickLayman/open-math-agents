import research.KotzigAlmostCoverUniform
import research.KotzigSmallCoverUniform
import research.KotzigAbsorbingUniform
import research.KotzigExactPathFinisher
import research.KotzigPathParameters

/-! # Combining the three uniform path properties at a common length -/
namespace KotzigPathStageAssembly
open Finset KotzigReservoir KotzigCoupling KotzigCyclicPrescribed KotzigRainbowPathFamily

theorem finish {n m₁ m₂ m₃ k s t h : ℕ} (hn : 0 < n)
    (res : k%12=7) (dvd : 695 ∣ k)
    (V : Finset (Host n)) (D : Finset (Fin n))
    (w₁ w₂ w₃ : Fin n ⊕ Host n → Bool)
    (first : KotzigAlmostCoverUniform.Coverable hn m₁ s ((k-7)/3) V D w₁)
    (second : KotzigSmallCoverUniform.Coverable hn m₂ ((k-3)/4) s w₂)
    (third : KotzigAbsorbingUniform.Absorbs hn m₃ (k/695-1) h w₃)
    (ends : (((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) × Fin 2) ↪ Host n)
    (T : Finset (Fin n))
    (ct : D ∪ rainbowPool w₁ ⊆ T) (bt : rainbowPool w₂ ⊆ T) (et : rainbowPool w₃ ⊆ T)
    (ce : Disjoint (D ∪ rainbowPool w₁) (rainbowPool w₂ ∪ rainbowPool w₃))
    (be : Disjoint (rainbowPool w₂) (rainbowPool w₃))
    (uw : Disjoint (V ∪ bitSet (fun x => w₁ (.inr x))) (bitSet (fun x => w₂ (.inr x))))
    (uwz : Disjoint (V ∪ bitSet (fun x => w₁ (.inr x)) ∪ bitSet (fun x => w₂ (.inr x)))
      (bitSet (fun x => w₃ (.inr x))))
    (fresh : Disjoint (V ∪ bitSet (fun x => w₁ (.inr x)) ∪ bitSet (fun x => w₂ (.inr x)) ∪
      bitSet (fun x => w₃ (.inr x))) (univ.image ends))
    (total : T.card=(m₁+m₂+m₃)*k)
    (bsize : (rainbowPool w₂).card+s=m₂*k+t)
    (lower : t ≤ (rainbowPool w₂).card) (upper : (rainbowPool w₂).card ≤ h) :
    ∃ P : Family (KotzigRandomSwitcher.nd n hn) (fun i => ends (i,0)) (fun i => ends (i,1))
      (V ∪ bitSet (fun x => w₁ (.inr x)) ∪ bitSet (fun x => w₂ (.inr x)) ∪
        bitSet (fun x => w₃ (.inr x))) k, P.palette=T := by
  classical
  obtain ⟨_,smallLen,almostLen,absorbLen,_⟩ := KotzigPathParameters.lengths k res dvd
  dsimp only [KotzigAlmostCoverUniform.Coverable] at first
  dsimp only [KotzigSmallCoverUniform.Coverable] at second
  rw [almostLen] at first
  rw [smallLen] at second
  let e₁ : (Fin m₁ × Fin 2) ↪ Host n :=
    ⟨fun x => ends (.inl (.inl x.1),x.2),by intro a b eq; simpa [Prod.ext_iff] using ends.injective eq⟩
  let e₂ : (Fin m₂ × Fin 2) ↪ Host n :=
    ⟨fun x => ends (.inl (.inr x.1),x.2),by intro a b eq; simpa [Prod.ext_iff] using ends.injective eq⟩
  let e₃ : (Fin m₃ × Fin 2) ↪ Host n :=
    ⟨fun x => ends (.inr x.1,x.2),by intro a b eq; simpa [Prod.ext_iff] using ends.injective eq⟩
  have fresh₁ : Disjoint V (univ.image e₁) := by
    apply fresh.mono
    · exact subset_union_left.trans (subset_union_left.trans subset_union_left)
    · intro x hx
      obtain ⟨i,_,eq⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨(.inl (.inl i.1),i.2),mem_univ _,eq⟩
  obtain ⟨A,ae,_,asize,absorb⟩ := third e₃ (rainbowPool w₂) be.symm t lower upper
  rw [absorbLen] at asize absorb
  apply KotzigExactPathFinisher.finish k (KotzigRandomSwitcher.nd n hn) ends
    (V ∪ bitSet (fun x => w₁ (.inr x))) (bitSet (fun x => w₂ (.inr x)))
    (bitSet (fun x => w₃ (.inr x))) T (D ∪ rainbowPool w₁) (rainbowPool w₂) (rainbowPool w₃)
    ct bt et ce be uw uwz fresh s t (by simpa using total) (by simpa using bsize)
  · intro P contains sub size
    exact first e₁ fresh₁ P contains (by simpa only [Fintype.card_fin] using size.ge)
  · intro R sub apart size
    exact second R apart size.le e₂
  · exact ⟨A,ae,by simpa using asize,absorb⟩

end KotzigPathStageAssembly
