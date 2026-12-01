import research.KotzigAlmostCoverReservoirs

/-! # Uniform vanishing failure for the almost-cover reservoirs -/
namespace KotzigAlmostCoverProbability
open Filter Topology KotzigThreshold KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigCyclicPrescribed KotzigAlmostCoverReservoirs

noncomputable def error (A B P S T L n : ℕ) : ℝ :=
  KotzigRandomRepleteSet.envelope P n + 2*(scale n:ℝ)^L*KotzigLayeredReservoirProbability.error A B n +
  (2*(scale n:ℝ)^L+1)*Real.exp (-(1/(scale n:ℝ)^T)^2*n) +
  KotzigShortPathProbability.error (fun m => 1/(scale m:ℝ)^S) n

theorem decay (A B P S T L : ℕ) : Tendsto (error A B P S T L) atTop (𝓝 0) := by
  have replete : Tendsto (KotzigRandomRepleteSet.envelope P) atTop (𝓝 0) := by
    simpa using KotzigRandomRepleteSet.envelope_decay P 0
  have matching := (KotzigLayeredReservoirProbability.decay A B L).const_mul 2
  have palette := ((KotzigLayeredPaletteProbability.decay T L).const_mul 2).add
    (KotzigLayeredPaletteProbability.decay T 0)
  have connector := KotzigShortPathProbability.density_decay S (fun n => 1/(scale n:ℝ)^S)
    (Eventually.of_forall (fun _ => le_refl _))
  have lim := ((replete.add matching).add palette).add connector
  simp only [mul_zero,add_zero] at lim
  apply lim.congr
  intro n
  simp only [error,pow_zero,one_mul]
  ring

theorem bound (A B P S T L n l : ℕ) (p s t : ℝ)
    (pl : 1/(scale n:ℝ)^P ≤ p) (sl : 1/(scale n:ℝ)^S ≤ s)
    (tl : 1/(scale n:ℝ)^T ≤ t) (layers : l ≤ (scale n)^L) :
    2*n*Real.exp (-p^4*n/192) + (2*l)*KotzigLayeredReservoirProbability.error A B n +
      (2*l+1)*Real.exp (-t^2*n) + (2*n+1)^2*Real.exp (1-s^5*n/64) ≤
      error A B P S T L n := by
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have card : (l:ℝ) ≤ (scale n:ℝ)^L := by exact_mod_cast layers
  have a := KotzigRandomRepleteSet.envelope_bound P n p pl
  have bnd : (2*(l:ℝ))*KotzigLayeredReservoirProbability.error A B n ≤
      2*(scale n:ℝ)^L*KotzigLayeredReservoirProbability.error A B n := by
    exact mul_le_mul_of_nonneg_right (by linarith) (KotzigLayeredReservoirProbability.error_nonneg A B n)
  have exp_t : Real.exp (-t^2*n) ≤ Real.exp (-(1/(scale n:ℝ)^T)^2*n) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1/(scale n:ℝ)^T) tl 2)
      (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [h]
  have cnd : (2*(l:ℝ)+1)*Real.exp (-t^2*n) ≤
      (2*(scale n:ℝ)^L+1)*Real.exp (-(1/(scale n:ℝ)^T)^2*n) :=
    mul_le_mul (by linarith) exp_t (Real.exp_pos _).le (by positivity)
  have d : (2*(n:ℝ)+1)^2*Real.exp (1-s^5*n/64) ≤
      KotzigShortPathProbability.error (fun m => 1/(scale m:ℝ)^S) n := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1/(scale n:ℝ)^S) sl 5)
      (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [h]
  unfold error
  linarith only [a,bnd,cnd,d]

/-- A common threshold works for every finite coupling with these marginal
laws. The construction's exact finite size and disjointness conditions are
kept in AlmostCoverReservoirs.cover. -/
theorem whp (A B P S T L : ℕ) (ε : ℝ) (ε0 : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ hn : 0 < n, ∀ r β p c v s t : ℝ,
    1/(scale n:ℝ)^A ≤ r → r ≤ 1/2 → 1/(scale n:ℝ)^B ≤ β → β ≤ 1 →
    1/(scale n:ℝ)^P ≤ p → p ≤ 1 → 1/(scale n:ℝ)^S ≤ s →
    s ≤ c → s ≤ v → c ≤ 1 → v ≤ 1 → 1/(scale n:ℝ)^T ≤ t → t ≤ 1 →
    ∀ l b : ℕ, l ≤ (scale n)^L → (b:ℝ) ≤ s^5*n/128 →
    ∀ {Ω : Type*} [Fintype Ω], ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
    ∀ (X : Ω → Host n → Bool) (W : Fin l → Ω → Host n → Bool)
      (C : (Fin l × Fin 2) → Ω → Fin n → Bool) (w : Ω → Fin n ⊕ Host n → Bool),
    HasLaw ρ X (fun _ => p) → (∀ j, HasLaw ρ (W j) (fun _ => r/2)) →
    (∀ i, HasLaw ρ (C i) (fun _ => r)) → HasLaw ρ w (rates c v) →
    prob ρ (fun ω => ¬Good hn (X ω) (fun j => W j ω) (fun i => C i ω) (w ω)
      p (((2*l*r+c)+2*t*(2*l+1))*n) ⌊r*n⌋₊ ⌊β*n⌋₊ b) < ε := by
  filter_upwards [KotzigLayeredReservoirProbability.gates A B,
    (decay A B P S T L).eventually_lt_const ε0,eventually_ge_atTop 16] with n gate small largeN
  intro hn r β p c v s t rl ru bl bu pl p1 sl sc sv c1 v1 tl t1 l b layers budget Ω _ ρ nn X W C w xl vl cl wl
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have p0 : 0 ≤ p := (by positivity : 0 ≤ 1/(scale n:ℝ)^P).trans pl
  have s0 : 0 ≤ s := (by positivity : 0 ≤ 1/(scale n:ℝ)^S).trans sl
  have t0 : 0 ≤ t := (by positivity : 0 ≤ 1/(scale n:ℝ)^T).trans tl
  obtain ⟨r0,r1,b0,e0,e1,eg,eb,er,room,cubic,large⟩ := gate r β rl ru bl bu
  exact (KotzigAlmostCoverReservoirs.failure hn largeN A B r β r0 r1 b0 bu
    e0 e1 eg eb er room cubic large p c v s t p0 p1 s0 sc sv c1 v1 t0 t1 b budget
    ρ nn X W C w xl vl cl wl).trans_lt
    ((bound A B P S T L n l p s t pl sl tl layers).trans_lt small)

end KotzigAlmostCoverProbability
