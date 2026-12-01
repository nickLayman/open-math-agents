import research.KotzigShortPathRate
import research.KotzigThresholdVariable

/-! # Short connectors with shrinking, unequal reservoir densities -/
namespace KotzigShortPathProbability
open Finset Filter Topology KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigShortConnections KotzigThreshold KotzigCyclicPrescribed

theorem robust_mono {n k : ℕ} (hn : 0 < n) {S T : Finset (Fin n ⊕ Host n)}
    (sub : S ⊆ T) (ok : Robust hn S k) : Robust hn T k := by
  intro u v ne B size
  obtain ⟨P,pu,pv,valid,inside,fresh⟩ := ok u v ne B size
  exact ⟨P,pu,pv,valid,inside.trans sub,fresh⟩

theorem unequal_rate {n : ℕ} (hn : 0 < n) (large : 16 ≤ n) (p q s : ℝ)
    (s0 : 0 ≤ s) (sp : s ≤ p) (sq : s ≤ q) (p1 : p ≤ 1) (q1 : q ≤ 1)
    (k : ℕ) (budget : (k:ℝ) ≤ s^5*n/128) :
    mass (rates p q) (fun w => ¬Robust hn (bitSet w) k) ≤
      (2*(n:ℝ)+1)^2*Real.exp (1-s^5*n/64) := by
  classical
  have dom := decreasing_mass (fun _ : Fin n ⊕ Host n => s) (rates p q)
    (fun _ => s0) (fun j => by cases j <;> assumption)
    (fun j => by cases j <;> assumption) (fun w => ¬Robust hn (bitSet w) k)
    (fun _ _ sub bad good => bad (robust_mono hn sub good))
  have same : mass (fun _ : Fin n ⊕ Host n => s) (fun w => ¬Robust hn (bitSet w) k) =
      prob (bitMass s) (fun w => ¬Robust hn (bitSet w) k) := by
    simp only [mass,prob,weight,bitMass]
  exact dom.trans (same ▸ KotzigShortPathRate.rate hn large s s0 (sp.trans p1) k budget)

noncomputable def error (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  (2*(n:ℝ)+1)^2*Real.exp (1-s n^5*n/64)

theorem error_nonneg (s : ℕ → ℝ) (n : ℕ) : 0 ≤ error s n := by
  unfold error
  positivity

theorem amplified_decay (A d : ℕ) (s : ℕ → ℝ)
    (lower : ∀ᶠ n in atTop, 1/(scale n:ℝ)^A ≤ s n) :
    Tendsto (fun n : ℕ => (n:ℝ)^d*error s n) atTop (𝓝 0) := by
  have bound : ∀ᶠ n in atTop, (1/64:ℝ)/(scale n:ℝ)^(A*5) ≤ s n^5/64 := by
    filter_upwards [lower] with n hn
    have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(scale n:ℝ)^A) hn 5
    have eq : (1/(scale n:ℝ)^A)^5/64 = (1/64:ℝ)/(scale n:ℝ)^(A*5) := by
      rw [div_pow,one_pow,← pow_mul]
      ring
    exact eq ▸ div_le_div_of_nonneg_right h (by norm_num)
  have lim := (KotzigThresholdVariable.concentration (A*5) (d+2) (1/64) (by norm_num)
    (fun n => s n^5/64) bound).const_mul (9*Real.exp 1)
  simp only [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg (by positivity) (error_nonneg s n))) _ lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have quad : (2*(n:ℝ)+1)^2 ≤ 9*(n:ℝ)^2 := by
    calc
      _ ≤ (3*(n:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have exp : Real.exp (1-s n^5*n/64)=Real.exp 1*Real.exp (-(s n^5/64)*n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h : error s n ≤ (9*(n:ℝ)^2)*(Real.exp 1*Real.exp (-(s n^5/64)*n)) := by
    unfold error
    rw [exp]
    exact mul_le_mul_of_nonneg_right quad (by positivity)
  calc
    _ ≤ (n:ℝ)^d*((9*(n:ℝ)^2)*(Real.exp 1*Real.exp (-(s n^5/64)*n))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem density_decay (A : ℕ) (s : ℕ → ℝ)
    (lower : ∀ᶠ n in atTop, 1/(scale n:ℝ)^A ≤ s n) :
    Tendsto (error s) atTop (𝓝 0) := by
  simpa using amplified_decay A 0 s lower

/-- Different reservoirs need no independence from one another. -/
theorem family_rate {n : ℕ} (hn : 0 < n) (large : 16 ≤ n)
    {I Ω : Type*} [Fintype I] [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω)
    (w : I → Ω → Fin n ⊕ Host n → Bool) (p q : I → ℝ) (s : ℝ) (s0 : 0 ≤ s)
    (sp : ∀ i, s ≤ p i) (sq : ∀ i, s ≤ q i) (p1 : ∀ i, p i ≤ 1) (q1 : ∀ i, q i ≤ 1)
    (law : ∀ i, HasLaw ρ (w i) (rates (p i) (q i))) (k : I → ℕ)
    (budget : ∀ i, (k i:ℝ) ≤ s^5*n/128) :
    prob ρ (fun ω => ∃ i, ¬Robust hn (bitSet (w i ω)) (k i)) ≤
      Fintype.card I*((2*(n:ℝ)+1)^2*Real.exp (1-s^5*n/64)) := by
  classical
  have one (i : I) : prob ρ (fun ω => ¬Robust hn (bitSet (w i ω)) (k i)) ≤
      (2*(n:ℝ)+1)^2*Real.exp (1-s^5*n/64) := by
    rw [law i (fun v => ¬Robust hn (bitSet v) (k i))]
    exact unequal_rate hn large (p i) (q i) s s0 (sp i) (sq i) (p1 i) (q1 i) (k i) (budget i)
  have bound := union_bound univ ρ (fun ω _ => nn ω) univ
      (fun i ω => ¬Robust hn (bitSet (w i ω)) (k i))
      ((2*(n:ℝ)+1)^2*Real.exp (1-s^5*n/64)) (fun i _ => by
        apply le_trans _ (one i)
        unfold prob
        apply sum_le_sum
        intro ω _
        by_cases h : Robust hn (bitSet (w i ω)) (k i) <;> simp [h])
  simp only [mem_univ,true_and,card_univ] at bound
  apply le_trans _ bound
  unfold prob
  apply sum_le_sum
  intro ω _
  by_cases h : ∃ i, ¬Robust hn (bitSet (w i ω)) (k i) <;> simp [h]

/-- The conclusion is uniform in the ambient probability space, reservoir
realization, and deletion budget. Neither density needs to be fixed. -/
theorem whp (A : ℕ) (s : ℕ → ℝ)
    (lower : ∀ᶠ n in atTop, 1/(scale n:ℝ)^A ≤ s n) (ε : ℝ) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ p q : ℝ,
      s n ≤ p → s n ≤ q → p ≤ 1 → q ≤ 1 →
      ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (w : Ω → Fin n ⊕ Host n → Bool),
      HasLaw ρ w (rates p q) → ∀ k : ℕ, (k:ℝ) ≤ s n^5*n/128 →
      prob ρ (fun ω => ¬Robust hn (bitSet (w ω)) k) < ε := by
  filter_upwards [(density_decay A s lower).eventually_lt_const ε0,lower,eventually_ge_atTop 16]
    with n small low large
  intro hn p q sp sq p1 q1 Ω _ ρ w law k budget
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have s0 : 0 ≤ s n := (by positivity : 0 ≤ 1/(scale n:ℝ)^A).trans low
  rw [law (fun v => ¬Robust hn (bitSet v) k)]
  exact (unequal_rate hn large p q (s n) s0 sp sq p1 q1 k budget).trans_lt small

theorem family_whp (A d : ℕ) (s : ℕ → ℝ)
    (lower : ∀ᶠ n in atTop, 1/(scale n:ℝ)^A ≤ s n) (ε : ℝ) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {I Ω : Type*} [Fintype I] [Fintype Ω],
      Fintype.card I ≤ n^d → ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
      ∀ (w : I → Ω → Fin n ⊕ Host n → Bool) (p q : I → ℝ),
      (∀ i, s n ≤ p i) → (∀ i, s n ≤ q i) → (∀ i, p i ≤ 1) → (∀ i, q i ≤ 1) →
      (∀ i, HasLaw ρ (w i) (rates (p i) (q i))) → ∀ k : I → ℕ,
      (∀ i, (k i:ℝ) ≤ s n^5*n/128) →
      prob ρ (fun ω => ∃ i, ¬Robust hn (bitSet (w i ω)) (k i)) < ε := by
  filter_upwards [(amplified_decay A d s lower).eventually_lt_const ε0,lower,eventually_ge_atTop 16]
    with n small low large
  intro hn I Ω _ _ count ρ nn w p q sp sq p1 q1 law k budget
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have s0 : 0 ≤ s n := (by positivity : 0 ≤ 1/(scale n:ℝ)^A).trans low
  apply (family_rate hn large ρ nn w p q (s n) s0 sp sq p1 q1 law k budget).trans_lt
  apply lt_of_le_of_lt _ small
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (error_nonneg s n)

end KotzigShortPathProbability
