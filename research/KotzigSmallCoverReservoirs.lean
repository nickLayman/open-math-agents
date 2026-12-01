import research.KotzigSmallColourCover
import research.KotzigRainbowPathFamily
import research.KotzigRandomRepleteSet
import research.KotzigShortPathProbability
import research.KotzigFieldProjection

/-! # Reservoir conditions for covering an arbitrary small colour set -/
namespace KotzigSmallCoverReservoirs
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigConditionalRepletion KotzigShortConnections KotzigRainbowPathFamily

def Good {n : ℕ} (hn : 0 < n) (z w : Fin n ⊕ Host n → Bool) (p q : ℝ) (b : ℕ) : Prop :=
  Replete hn (bitSet (fun x => z (.inr x))) (bitSet (fun x => z (.inr x))) (p^2*n) ∧
  q*n/4 ≤ ((rainbowPool z).card:ℝ) ∧ Robust hn (bitSet w) b

theorem cover {n m r b : ℕ} (hn : 0 < n) (z w : Fin n ⊕ Host n → Bool)
    (p q : ℝ) (good : Good hn z w p q b)
    (V : Finset (Host n)) (B S : Finset (Fin n))
    (zv : bitSet (fun x => z (.inr x)) ⊆ V) (wv : bitSet (fun x => w (.inr x)) ⊆ V)
    (zc : rainbowPool z ⊆ B) (wc : rainbowPool w ⊆ B)
    (apart : Disjoint (rainbowPool z) (rainbowPool w)) (sb : Disjoint S B)
    (ends : (Fin m × Fin 2) ↪ Host n) (small : S.card ≤ m*r)
    (capacity : (m*r:ℕ) ≤ q*(n:ℝ)/4) (rich : (8*m*(r+1):ℕ) < p^2*(n:ℝ))
    (room : 7*m*(r+1) ≤ b) :
    ∃ F : Family (KotzigRandomSwitcher.nd n hn) (fun i => ends (i,0)) (fun i => ends (i,1))
      V (4*r+3), S ⊆ F.palette ∧ F.palette ⊆ S ∪ B := by
  classical
  obtain ⟨replete,size,robust⟩ := good
  have cap : Fintype.card (Fin m × Fin r) ≤ (S ∪ rainbowPool z).card := by
    have h : m*r ≤ (rainbowPool z).card := by exact_mod_cast capacity.trans size
    simpa using h.trans (card_le_card (subset_union_right (s₁:=S)))
  have edges (d) : ((univ.image ends).card+2*Fintype.card (Fin m × Fin r))*4 <
      (KotzigRandomSwitcher.edges (KotzigRandomSwitcher.nd n hn)
        (bitSet (fun x => z (.inr x))) (bitSet (fun x => z (.inr x))) d).card := by
    have h := rich.trans_le (replete d)
    have eq : ((univ.image ends).card+2*Fintype.card (Fin m × Fin r))*4=8*m*(r+1) := by
      simp only [card_image_of_injective _ ends.injective,card_univ,Fintype.card_prod,Fintype.card_fin]
      ring
    rw [eq]
    exact_mod_cast h
  have field : (rainbowPool w).disjSum (bitSet (fun x => w (.inr x)))=bitSet w := by
    ext x
    cases x <;> simp [rainbowPool,bitSet]
  obtain ⟨path,first,last,inside,rain,palette,covered⟩ := KotzigSmallColourCover.cover hn ends
    S (rainbowPool z) (rainbowPool w) (bitSet (fun x => z (.inr x)))
    (bitSet (fun x => w (.inr x))) b (by simpa using small) cap (fun d _ => edges d)
    (disjoint_union_left.mpr ⟨sb.mono_right wc,apart⟩) (field.symm ▸ robust)
    (by simpa [mul_assoc] using room)
  refine ⟨⟨path,first,last,fun i j a b => (union_subset zv wv) (inside i j a b),rain⟩,covered,?_⟩
  exact palette.trans (union_subset (union_subset subset_union_left (zc.trans subset_union_right))
    (wc.trans subset_union_right))

theorem failure {n : ℕ} (hn : 0 < n) (large : 16 ≤ n)
    (p q c v s : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (s0 : 0 ≤ s) (sc : s ≤ c) (sv : s ≤ v) (c1 : c ≤ 1) (v1 : v ≤ 1)
    (b : ℕ) (budget : (b:ℝ) ≤ s^5*n/128)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω)
    (z w : Ω → Fin n ⊕ Host n → Bool)
    (zl : HasLaw ρ z (rates q p)) (wl : HasLaw ρ w (rates c v)) :
    prob ρ (fun ω => ¬Good hn (z ω) (w ω) p q b) ≤
      2*n*Real.exp (-p^4*n/192)+Real.exp (-q*n/4)+(2*n+1)^2*Real.exp (1-s^5*n/64) := by
  classical
  let E ω := ¬Replete hn (bitSet (fun x => z ω (.inr x))) (bitSet (fun x => z ω (.inr x))) (p^2*n)
  let F ω := ((rainbowPool (z ω)).card:ℝ) < q*n/4
  let H ω := ¬Robust hn (bitSet (w ω)) b
  have a : prob ρ E ≤ 2*n*Real.exp (-p^4*n/192) :=
    KotzigRandomRepleteSet.law_failure hn p p0 p1 ρ _ (KotzigFieldProjection.marginals ρ z q p zl).1
  have bnd : prob ρ F ≤ Real.exp (-q*n/4) := by
    apply (zl (fun v => ((rainbowPool v).card:ℝ) < q*n/4)).trans_le
    simpa only [Fintype.card_fin] using (size_tails (K:=Fin n) (V:=Host n) q p q0 p0 q1 p1).1
  have cnd : prob ρ H ≤ (2*n+1)^2*Real.exp (1-s^5*n/64) :=
    (wl _).trans_le (KotzigShortPathProbability.unequal_rate hn large c v s s0 sc sv c1 v1 b budget)
  have combine : prob ρ (fun ω => ¬Good hn (z ω) (w ω) p q b) ≤ prob ρ E+prob ρ F+prob ρ H := by
    unfold prob
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro ω _
    have eq : ¬Good hn (z ω) (w ω) p q b ↔ E ω ∨ F ω ∨ H ω := by
      simp only [Good,E,F,H,not_and_or,not_le]
    dsimp only
    simp only [eq]
    by_cases e : E ω <;> by_cases f : F ω <;> by_cases h : H ω <;>
      simp [e,f,h] <;> linarith [nn ω]
  linarith only [combine,a,bnd,cnd]

end KotzigSmallCoverReservoirs
