import research.KotzigAlmostCoverParent
import research.KotzigAlmostCoverBudget

/-! # Uniform almost-cover paths for adaptively chosen endpoints and palettes
The finite parameter inequalities remain explicit; the randomized reservoir
construction and the universal quantifiers are discharged here.
-/
namespace KotzigAlmostCoverUniform
open Finset Filter Topology KotzigThreshold KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigCyclicPrescribed KotzigRainbowPathFamily KotzigAlmostCoverSplit KotzigAlmostCoverBudget

def Coverable {n : ℕ} (hn : 0 < n) (m h l : ℕ) (V : Finset (Host n))
    (D : Finset (Fin n)) (w : Fin n ⊕ Host n → Bool) : Prop :=
  ∀ ends : (Fin m × Fin 2) ↪ Host n, Disjoint V (univ.image ends) →
    ∀ P : Finset (Fin n), D ∪ rainbowPool w ⊆ P → m*(3*l+7)+h ≤ P.card →
      ∃ F : Family (KotzigRandomSwitcher.nd n hn) (fun i => ends (i,0)) (fun i => ends (i,1))
        (V ∪ bitSet (fun x => w (.inr x))) (3*l+7), F.palette ⊆ P

theorem from_ready {n m h l : ℕ} (hn : 0 < n)
    (V : Finset (Host n)) (D : Finset (Fin n)) (w : Fin n ⊕ Host n → Bool)
    (p c t : ℝ)
    (ready : Ready (l:=l) hn V D w p
      (((2*l*((capacity m h l:ℕ):ℝ)/n+c)+2*t*(2*l+1))*n)
      (capacity m h l) (loss h l) (14*m))
    (connector : c*n ≤ (h:ℝ)/4) (deviation : t*(2*l+1)*n ≤ (h:ℝ)/8)
    (rich : (8*((l+1)*capacity m h l):ℕ) < p^2*(n:ℝ))
    (apart : Disjoint V (bitSet (fun x => w (.inr x))))
    (colours : Disjoint D (rainbowPool w)) : Coverable hn m h l V D w := by
  intro ends fresh P contains size
  apply KotzigAlmostCoverParent.cover hn V D w p _ ready ends P contains
  · exact (palette n m h l hn c t connector deviation).trans (by exact_mod_cast size)
  · exact rich
  · exact (counts m h l).1
  · exact fresh
  · exact apart
  · exact colours
  · exact le_rfl

theorem whp (A B P S T L : ℕ) (ε : ℝ) (ε0 : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ hn : 0 < n, ∀ m h l : ℕ, m ≤ n/4 → h ≤ n → l ≤ (scale n)^L →
    1/(scale n:ℝ)^A ≤ (capacity m h l:ℝ)/n →
    1/(scale n:ℝ)^B ≤ (loss h l:ℝ)/n →
    ∀ a d p c v s t : ℝ, a ≤ 1 → d ≤ 1 →
    1/(scale n:ℝ)^P ≤ p → p ≤ 1 → 1/(scale n:ℝ)^S ≤ s →
    s ≤ c → s ≤ v → c ≤ 1 → v ≤ 1 → 1/(scale n:ℝ)^T ≤ t → t ≤ 1 →
    (14*m:ℕ) ≤ s^5*(n:ℝ)/128 → c*n ≤ (h:ℝ)/4 → t*(2*l+1)*n ≤ (h:ℝ)/8 →
    (8*((l+1)*capacity m h l):ℕ) < p^2*(n:ℝ) →
    p+l*(((capacity m h l:ℕ):ℝ)/n/2) ≤ a →
    (2*l)*((capacity m h l:ℕ):ℝ)/n ≤ d →
    ∀ {Ω : Type*} [Fintype Ω], ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
    ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (w : Ω → Fin n ⊕ Host n → Bool),
    HasLaw ρ V (fun _ => a) → HasLaw ρ D (fun _ => d) → HasLaw ρ w (rates c v) →
    (∀ ω, Disjoint (bitSet (V ω)) (bitSet (fun x => w ω (.inr x)))) →
    (∀ ω, Disjoint (bitSet (D ω)) (rainbowPool (w ω))) →
    prob ρ (fun ω => ¬Coverable hn m h l (bitSet (V ω)) (bitSet (D ω)) (w ω)) < ε := by
  filter_upwards [KotzigAlmostCoverSplit.whp A B P S T L ε ε0] with n good
  intro hn m h l small slack layers rl bl a d p c v s t a1 d1 pl p1 sl sc sv c1 v1 tl t1
    budget connector deviation rich vb cb Ω _ ρ nn V D w vl dl wl apart colours
  obtain ⟨ru,bu⟩ := density_upper n m h l hn small slack
  obtain ⟨rq,bq⟩ := floors n (capacity m h l) (loss h l) hn
  have bound := good hn a d (((capacity m h l:ℕ):ℝ)/n) (((loss h l:ℕ):ℝ)/n) p c v s t
    a1 d1 rl ru bl bu pl p1 sl sc sv c1 v1 tl t1 l (14*m) layers budget vb
    (by simpa only [mul_div_assoc] using cb) ρ nn V D w vl dl wl
  have clean : prob ρ (fun ω => ¬Ready (l:=l) hn (bitSet (V ω)) (bitSet (D ω)) (w ω) p
      (((2*l*((capacity m h l:ℕ):ℝ)/n+c)+2*t*(2*l+1))*n)
      (capacity m h l) (loss h l) (14*m)) < ε := by
    simpa only [rq,bq,← mul_div_assoc] using bound
  apply lt_of_le_of_lt _ clean
  apply prob_mono ρ nn
  intro ω bad ready
  exact bad (from_ready hn _ _ _ p c t ready connector deviation rich (apart ω) (colours ω))

end KotzigAlmostCoverUniform
