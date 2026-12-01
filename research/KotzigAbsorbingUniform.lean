import research.KotzigAbsorbingPathFamily
import research.KotzigPathAbsorberProbability
import research.KotzigFieldProjection
import research.KotzigThresholdTails

/-! # Uniform absorbing path families in a random reservoir -/
set_option maxRecDepth 4096

namespace KotzigAbsorbingUniform
open Finset Filter Topology KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigCyclicPrescribed KotzigRainbowPathFamily KotzigPathAbsorberProbability

theorem law_lower {A Ω : Type*} [Fintype A] [DecidableEq A] [Fintype Ω]
    (ρ : Ω → ℝ) (X : Ω → A → Bool) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (law : HasLaw ρ X (fun _ => p)) :
    prob ρ (fun ω => ((bitSet (X ω)).card:ℝ) < p*Fintype.card A/4) ≤
      Real.exp (-p*Fintype.card A/4) := by
  classical
  let E (v : A → Bool) := ((bitSet v).card:ℝ) < p*Fintype.card A/4
  have tail := (size_tails (K:=A) (V:=Empty) p 0 p0 (by norm_num) p1 (by norm_num)).1
  have transport := KotzigFieldProjection.colour_mass (V:=Empty) p 0 E
  change mass (rates p (0:ℝ)) (fun w => E (fun x => w (.inl x))) ≤ _ at tail
  rw [transport] at tail
  apply (law E).trans_le
  simpa only [mass,prob,weight,bitMass] using tail

def Absorbs {n : ℕ} (hn : 0 < n) (m r h : ℕ) (w : Fin n ⊕ Host n → Bool) : Prop :=
  ∀ ends : (Fin m × Fin 2) ↪ Host n, ∀ C : Finset (Fin n), Disjoint (rainbowPool w) C →
    ∀ t : ℕ, t ≤ C.card → C.card ≤ h →
      ∃ A, A ⊆ rainbowPool w ∧ Disjoint A C ∧ A.card+t=m*(695*(r+1)) ∧
        ∀ F ⊆ C, F.card=t →
          ∃ P : Family (KotzigRandomSwitcher.nd n hn) (fun i => ends (i,0)) (fun i => ends (i,1))
            (bitSet (fun x => w (.inr x))) (695*(r+1)), P.palette=A ∪ F

noncomputable def error (η : ℝ) (n : ℕ) : ℝ :=
  KotzigPathAbsorberProbability.error (fun _ => η^1500*η^694) n+2*Real.exp (-η*n/4)

theorem decay (η : ℝ) (η0 : 0 < η) : Tendsto (error η) atTop (𝓝 0) := by
  have a := tendsto_error 0 (η^1500*η^694) (by positivity) (fun _ => η^1500*η^694)
    (Eventually.of_forall (fun n => by simp))
  have b := (KotzigThresholdTails.concentration 0 0 0 (η/4) (by positivity)).const_mul 2
  have lim := a.add b
  simp only [mul_zero,add_zero] at lim
  apply lim.congr
  intro n
  simp only [error,pow_zero,mul_one,one_mul,div_one]
  rw [show -(η/4)*(n:ℝ)=-η*n/4 by ring]

set_option maxHeartbeats 800000 in
theorem failure {n m r h : ℕ} (hn : 0 < n) (large : 20000000 ≤ n)
    (hh : 0 < h) (pieces : m*(r+1)=3*h) (η : ℝ) (η0 : 0 ≤ η) (η1 : η ≤ 1)
    (colours : (3*h:ℕ) ≤ η*(n:ℝ)/4) (vertices : (m*(r+2):ℕ) ≤ η*(n:ℝ)/4)
    (budget : ((m*(r+2)+4*h+2194*(3*h):ℕ):ℝ) ≤ η^1500*η^694*n/80000000)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω)
    (w : Ω → Fin n ⊕ Host n → Bool) (law : HasLaw ρ w (rates η η)) :
    prob ρ (fun ω => ¬Absorbs hn m r h (w ω)) ≤ error η n := by
  classical
  let b := m*(r+2)+4*h+2194*(3*h)
  let E ω := ¬KotzigRandomPathAbsorber.Good hn b (w ω)
  let F ω := ((rainbowPool (w ω)).card:ℝ) < η*n/4
  let H ω := ((bitSet (fun x => w ω (.inr x))).card:ℝ) < η*n/4
  have deletions : (b:ℝ) ≤ η^1500*η^694*samples n/4 := by
    have s := mul_le_mul_of_nonneg_left (sample_lower large)
      (mul_nonneg (pow_nonneg η0 1500) (pow_nonneg η0 694))
    calc
      _ ≤ η^1500*η^694*n/80000000 := budget
      _ = (η^1500*η^694)*((n:ℝ)/20000000)/4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right s (by norm_num)
  have a : prob ρ E ≤ KotzigPathAbsorberProbability.error (fun _ => η^1500*η^694) n :=
    (law _).trans_le (uniform_exponential hn η η η0 η1 η0 η1 (samples n) b
      (packing_room (by omega)) deletions)
  have f : prob ρ F ≤ Real.exp (-η*n/4) := by
    apply (law (fun z => ((rainbowPool z).card:ℝ) < η*n/4)).trans_le
    simpa only [Fintype.card_fin] using (size_tails (K:=Fin n) (V:=Host n) η η η0 η0 η1 η1).1
  have v : prob ρ H ≤ Real.exp (-η*n/4) := by
    have tail := law_lower ρ (fun ω x => w ω (.inr x)) η η0 η1
      (KotzigFieldProjection.marginals ρ w η η law).1
    apply le_trans (prob_mono ρ nn ?_) (tail.trans ?_)
    · intro ω small
      have bound : η*(n:ℝ)/4 ≤ η*Fintype.card (Host n)/4 := by
        simp only [Host,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
        nlinarith [mul_nonneg η0 (Nat.cast_nonneg (α:=ℝ) n)]
      exact small.trans_le bound
    · apply Real.exp_le_exp.mpr
      simp only [Host,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      nlinarith [mul_nonneg η0 (Nat.cast_nonneg (α:=ℝ) n)]
  have implication (ω) : ¬Absorbs hn m r h (w ω) → E ω ∨ F ω ∨ H ω := by
    intro bad
    by_contra! good
    apply bad
    intro ends C apart t ts cs
    have pc : 3*h-t ≤ (rainbowPool (w ω)).card := by
      have card : (3*h:ℕ) ≤ (rainbowPool (w ω)).card := by
        exact_mod_cast colours.trans (le_of_not_gt good.2.1)
      omega
    have pv : m*(r+2) ≤ (bitSet (fun x => w ω (.inr x))).card := by
      exact_mod_cast vertices.trans (le_of_not_gt good.2.2)
    have ok : KotzigRandomPathAbsorber.Good hn b (w ω) := by
      simpa only [E,not_not] using good.1
    have result := KotzigAbsorbingPathFamily.choose (n:=n) (h:=h) (t:=t) (b:=b) (r:=r) (I:=Fin m)
      hn (by omega) hh (w ω) ok ends (by simpa only [Fintype.card_fin] using pieces)
      C apart ts cs pc (by simpa only [Fintype.card_fin] using pv)
      (by simp only [Fintype.card_fin,b,le_refl])
    simpa only [Fintype.card_fin] using result
  have union : prob ρ (fun ω => ¬Absorbs hn m r h (w ω)) ≤ prob ρ E+prob ρ F+prob ρ H := by
    unfold prob
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro ω _
    have imp := implication ω
    by_cases e : E ω <;> by_cases f : F ω <;> by_cases hc : H ω <;>
      by_cases bad : ¬Absorbs hn m r h (w ω) <;> simp_all <;> linarith [nn ω]
  unfold error
  linarith only [union,a,f,v]

theorem whp (η : ℝ) (η0 : 0 < η) (η1 : η ≤ 1) (ε : ℝ) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ m r h : ℕ, 0 < h → m*(r+1)=3*h →
    (3*h:ℕ) ≤ η*(n:ℝ)/4 → (m*(r+2):ℕ) ≤ η*(n:ℝ)/4 →
    ((m*(r+2)+4*h+2194*(3*h):ℕ):ℝ) ≤ η^1500*η^694*n/80000000 →
    ∀ {Ω : Type*} [Fintype Ω], ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
    ∀ w : Ω → Fin n ⊕ Host n → Bool, HasLaw ρ w (rates η η) →
    prob ρ (fun ω => ¬Absorbs hn m r h (w ω)) < ε := by
  filter_upwards [(decay η η0).eventually_lt_const ε0,eventually_ge_atTop 20000000] with n small large
  intro hn m r h hh pieces colours vertices budget Ω _ ρ nn w law
  exact (failure hn large hh pieces η η0.le η1 colours vertices budget ρ nn w law).trans_lt small

end KotzigAbsorbingUniform
