import research.KotzigLayeredReservoirProbability

/-! # Additive palette-size bounds for a growing family of reservoirs
Only the individual product marginal laws are used. The reservoirs may be
dependent, as they are when chosen by a categorical partition.
-/
namespace KotzigLayeredPaletteProbability
open Finset Filter Topology KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigThreshold

theorem law_upper {A Ω : Type*} [Fintype A] [DecidableEq A] [Fintype Ω]
    (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω) (X : Ω → A → Bool) (p t : ℝ)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (law : HasLaw ρ X (fun _ => p)) :
    prob ρ (fun ω => (p+2*t)*Fintype.card A < ((bitSet (X ω)).card:ℝ)) ≤
      Real.exp (-t^2*Fintype.card A) := by
  classical
  apply palette_tail ρ nn (fun ω => bitSet (X ω)) p t p0 p1 t0 t1
  intro s
  have h := law (fun w => s ⊆ bitSet w)
  have right : mass (fun _ => p) (fun w : A → Bool => s ⊆ bitSet w)=p^s.card := by
    apply Eq.trans _ (bit_cylinders (A:=A) p s)
    unfold mass
    apply sum_congr rfl
    intro w _
    by_cases incl : s ⊆ bitSet w <;> simp [incl,weight,bitMass]
  apply Eq.trans _ (h.trans right)
  unfold prob
  apply sum_congr rfl
  intro ω _
  by_cases incl : s ⊆ bitSet (X ω) <;> simp [incl]

theorem family_upper {n : ℕ} {I Ω : Type*} [Fintype I] [Fintype Ω]
    (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω) (X : I → Ω → Fin n → Bool)
    (p : I → ℝ) (t : ℝ) (p0 : ∀ i, 0 ≤ p i) (p1 : ∀ i, p i ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (law : ∀ i, HasLaw ρ (X i) (fun _ => p i)) :
    prob ρ (fun ω => ∃ i, (p i+2*t)*n < ((bitSet (X i ω)).card:ℝ)) ≤
      Fintype.card I*Real.exp (-t^2*n) := by
  classical
  let bad (i : I) (ω : Ω) := (p i+2*t)*n < ((bitSet (X i ω)).card:ℝ)
  have one i : prob ρ (bad i) ≤ Real.exp (-t^2*n) := by
    simpa [bad] using law_upper ρ nn (X i) (p i) t (p0 i) (p1 i) t0 t1 (law i)
  have bound := union_bound univ ρ (fun ω _ => nn ω) univ bad (Real.exp (-t^2*n)) (fun i _ => by
    apply le_trans _ (one i)
    unfold prob
    apply sum_le_sum
    intro ω _
    by_cases h : bad i ω <;> simp [h])
  simp only [mem_univ,true_and,card_univ] at bound
  apply le_trans _ bound
  unfold prob
  apply sum_le_sum
  intro ω _
  by_cases h : ∃ i, bad i ω <;> simp only [bad] at h ⊢ <;> simp [h]

theorem union_upper {n : ℕ} {I Ω : Type*} [Fintype I] [Fintype Ω]
    (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω) (X : I → Ω → Fin n → Bool)
    (p : I → ℝ) (t : ℝ) (p0 : ∀ i, 0 ≤ p i) (p1 : ∀ i, p i ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (law : ∀ i, HasLaw ρ (X i) (fun _ => p i)) :
    prob ρ (fun ω => ((∑ i, p i)+2*t*Fintype.card I)*n <
      ((univ.biUnion (fun i => bitSet (X i ω))).card:ℝ)) ≤
      Fintype.card I*Real.exp (-t^2*n) := by
  apply le_trans _ (family_upper ρ nn X p t p0 p1 t0 t1 law)
  apply prob_mono ρ nn
  intro ω fail
  by_contra! all
  have count : ((univ.biUnion (fun i => bitSet (X i ω))).card:ℝ) ≤
      ∑ i, ((bitSet (X i ω)).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  have upper := sum_le_sum (s:=univ) (fun i _ => all i)
  have eq : (∑ i, (p i+2*t)*(n:ℝ))=((∑ i, p i)+2*t*Fintype.card I)*n := by
    rw [← sum_mul,sum_add_distrib]
    simp [mul_comm]
  rw [eq] at upper
  exact (not_lt_of_ge (count.trans upper)) fail

theorem decay (B L : ℕ) : Tendsto (fun n : ℕ =>
    (scale n:ℝ)^L*Real.exp (-(1/(scale n:ℝ)^B)^2*n)) atTop (𝓝 0) := by
  have lim := KotzigThresholdTails.concentration (B*2) 0 L 1 (by norm_num)
  apply lim.congr
  intro n
  simp only [pow_zero,mul_one,div_pow,one_pow,← pow_mul,neg_mul]
  congr 1
  congr 1
  ring

theorem whp (B L : ℕ) (ε : ℝ) (ε0 : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ t : ℝ, 1/(scale n:ℝ)^B ≤ t → t ≤ 1 →
    ∀ {I Ω : Type*} [Fintype I] [Fintype Ω], Fintype.card I ≤ (scale n)^L →
    ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) → ∀ (X : I → Ω → Fin n → Bool)
      (p : I → ℝ), (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) →
      (∀ i, HasLaw ρ (X i) (fun _ => p i)) →
      prob ρ (fun ω => ((∑ i, p i)+2*t*Fintype.card I)*n <
        ((univ.biUnion (fun i => bitSet (X i ω))).card:ℝ)) < ε := by
  filter_upwards [(decay B L).eventually_lt_const ε0] with n small
  intro t low t1 I Ω _ _ size ρ nn X p p0 p1 law
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have t0 : 0 ≤ t := (by positivity : 0 ≤ 1/(scale n:ℝ)^B).trans low
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(scale n:ℝ)^B) low 2
  have exp : Real.exp (-t^2*n) ≤ Real.exp (-(1/(scale n:ℝ)^B)^2*n) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right sq (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [h]
  have card : (Fintype.card I:ℝ) ≤ (scale n:ℝ)^L := by exact_mod_cast size
  exact (union_upper ρ nn X p t p0 p1 t0 t1 law).trans_lt
    ((mul_le_mul card exp (Real.exp_pos _).le (by positivity)).trans_lt small)

end KotzigLayeredPaletteProbability
