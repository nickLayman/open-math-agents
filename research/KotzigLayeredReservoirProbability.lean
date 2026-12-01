import research.KotzigMiddleReservoirFinite
import research.KotzigThresholdFractions
import research.KotzigThresholdTails

/-! # Simultaneous matching reservoirs at shrinking densities

The regularity scale is explicit. All matching requests remain uniform over
the source sets chosen after the reservoirs have been observed.
-/
namespace KotzigLayeredReservoirProbability
open Finset Filter Topology KotzigThreshold KotzigThresholdFractions
  KotzigNibblePolynomialMargin KotzigReservoir KotzigCyclicPrescribed
  KotzigFinishingLaw KotzigCoupling

noncomputable def coefficient : ℝ := Real.exp (-2)/(5*20^8*1073741824)
def exponent (A B : ℕ) : ℕ := 2*A+7*B+1
noncomputable def eta (A B n : ℕ) : ℝ := 1/(scale n:ℝ)^(exponent A B)

theorem tolerance_lower (A B n : ℕ) (r β : ℝ)
    (rl : 1/(scale n:ℝ)^A ≤ r) (bl : 1/(scale n:ℝ)^B ≤ β) :
    coefficient/(scale n:ℝ)^(2*A+7*B) ≤ tolerance (r^2/5) (β/20)/20 := by
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have r0 : 0 ≤ r := (by positivity : 0 ≤ 1/(scale n:ℝ)^A).trans rl
  have c0 : 0 ≤ coefficient := by unfold coefficient; positivity
  have product := mul_le_mul (pow_le_pow_left₀ (by positivity) rl 2)
    (pow_le_pow_left₀ (by positivity) bl 7) (by positivity) (pow_nonneg r0 2)
  calc
    _ = coefficient*((1/(scale n:ℝ)^A)^2*(1/(scale n:ℝ)^B)^7) := by
      simp only [div_pow,one_pow,← pow_mul]
      rw [show 2*A+7*B=A*2+B*7 by omega,pow_add]
      field_simp
    _ ≤ coefficient*(r^2*β^7) := mul_le_mul_of_nonneg_left product c0
    _ = _ := by unfold coefficient tolerance; ring

/-- One eventual threshold works for every pair of densities in the stated
range, including densities chosen from the path length at that host size. -/
theorem gates (A B : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r β : ℝ,
    1/(scale n:ℝ)^A ≤ r → r ≤ 1/2 → 1/(scale n:ℝ)^B ≤ β → β ≤ 1 →
    0 < r ∧ r < 1 ∧ 0 < β ∧ 0 < eta A B n ∧ eta A B n ≤ 1/8 ∧
    eta A B n ≤ tolerance (r^2/5) (β/20)/20 ∧
    eta A B n ≤ β/10 ∧ eta A B n ≤ (1-r)/2 ∧
    10 ≤ eta A B n*n ∧ 18 ≤ (eta A B n)^3*n ∧
    72*(6:ℝ)^4 ≤ (tolerance (r^2/5) (β/20))^3*(5*n+2) := by
  have c0 : 0 < coefficient := by unfold coefficient; positivity
  have e0 : 0 < exponent A B := by unfold exponent; omega
  have grow : Tendsto (fun n : ℕ => (eta A B n)^3*n) atTop atTop := by
    convert n_div_power (exponent A B*3) using 1
    funext n
    simp only [eta,div_pow,one_pow,← pow_mul]
    ring
  filter_upwards [separated (2*A+7*B) (exponent A B) (by unfold exponent; omega) 1 coefficient c0,
    separated B (exponent A B) (by unfold exponent; omega) 1 (1/10) (by norm_num),
    (inverse_power (exponent A B) e0 1).eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    grow.eventually_ge_atTop 18] with n margin betaSmall small cubic
  intro r β rl r1 bl b1
  change eta A B n ≤ 1/8 at small
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have epos : 0 < eta A B n := by unfold eta; positivity
  have epow : (eta A B n)^3 ≤ eta A B n := by
    simpa using pow_le_pow_of_le_one epos.le (show eta A B n ≤ 1 by exact small.trans (by norm_num))
      (show 1 ≤ 3 by decide)
  have room := mul_le_mul_of_nonneg_right epow (Nat.cast_nonneg (α:=ℝ) n)
  have gamma : eta A B n ≤ tolerance (r^2/5) (β/20)/20 :=
    margin.le.trans (tolerance_lower A B n r β rl bl)
  refine ⟨lt_of_lt_of_le (by positivity) rl,by linarith,lt_of_lt_of_le (by positivity) bl,
    epos,small,gamma,?_,by linarith,by linarith,cubic,?_⟩
  · calc
      eta A B n ≤ (1/10:ℝ)/(scale n:ℝ)^B := betaSmall.le
      _ = (1/(scale n:ℝ)^B)/10 := by ring
      _ ≤ β/10 := div_le_div_of_nonneg_right bl (by norm_num)
  · have cub : (20*eta A B n)^3 ≤ (tolerance (r^2/5) (β/20))^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [gamma]) 3
    calc
      _ ≤ 40000*((eta A B n)^3*n) := by norm_num; linarith only [cubic]
      _ = (20*eta A B n)^3*(5*n) := by ring
      _ ≤ _ := mul_le_mul cub (by linarith [Nat.cast_nonneg (α:=ℝ) n])
        (by positivity) (pow_nonneg (by linarith [gamma]) 3)

noncomputable def error (A B n : ℕ) : ℝ :=
  (2*(n:ℝ)+1)*(4*Real.exp (((eta A B n)^3/54)/96-((eta A B n)^3/54)^2*(2*n+1)/576))

theorem error_nonneg (A B n : ℕ) : 0 ≤ error A B n := by unfold error; positivity

theorem decay (A B L : ℕ) :
    Tendsto (fun n : ℕ => (scale n:ℝ)^L*error A B n) atTop (𝓝 0) := by
  have lim := (KotzigThresholdTails.regularity (exponent A B*3) L (1/54) (by norm_num)).const_mul 4
  simp only [mul_zero] at lim
  apply lim.congr
  intro n
  have eq : (eta A B n)^3/54=(1/54:ℝ)/(scale n:ℝ)^(exponent A B*3) := by
    simp only [eta,div_pow,one_pow,← pow_mul]
    ring
  unfold error
  rw [eq]
  ring

open KotzigCyclicRegularity KotzigMiddleReservoir

theorem size_from_regular {n : ℕ} (hn : 0 < n) (r β η : ℝ)
    (r0 : 0 ≤ r) (r1 : r ≤ 1) (b1 : β ≤ 1) (e0 : 0 < η) (e1 : η ≤ 1/8)
    (eb : η ≤ β/10) (room : 10 ≤ η*n) (cubic : 18 ≤ η^3*n)
    (w : Host n → Bool) (regular : Regular id (r/2) (η^3/54) w) :
    (bitSet w).card ≤ ⌊r*n⌋₊+⌊β*n⌋₊ := by
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have τ0 : 0 < η*(n:ℝ) := by positivity
  have hL := Nat.le_ceil (η*(n:ℝ))
  have hU := (Nat.ceil_lt_add_one τ0.le).le
  have T : η*(n:ℝ) ≤ n/8 := by nlinarith [mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg (α:=ℝ) n)]
  have hsmall : ⌈η*(n:ℝ)⌉₊ < 2*n+1 := by
    exact_mod_cast (show (⌈η*(n:ℝ)⌉₊:ℝ) < 2*n+1 by linarith)
  have bound : ((2*n+1:ℕ):ℝ)*((2*n+1:ℕ)+(η^3/54)*((2*n+1:ℕ):ℝ)^2) ≤
      (⌈η*(n:ℝ)⌉₊:ℝ)*(η*n)^2 := by
    push_cast
    have host : 2*(n:ℝ)+1 ≤ 3*n := by linarith
    have lhs : (2*(n:ℝ)+1)*((2*n+1)+(η^3/54)*(2*n+1)^2) ≤
        (3*n)*((3*n)+(η^3/54)*(3*n)^2) := by gcongr
    have c := mul_le_mul_of_nonneg_right cubic (sq_nonneg (n:ℝ))
    have rh := mul_le_mul_of_nonneg_right hL (sq_nonneg (η*(n:ℝ)))
    nlinarith only [lhs,c,rh]
  have size := (abs_lt.mp (size_of_regular w (r/2) (η^3/54) (η*n)
    (by positivity) (by linarith) (by positivity) τ0 regular _ bound hsmall)).2
  have q := Nat.lt_floor_add_one (r*(n:ℝ))
  have b := Nat.lt_floor_add_one (β*(n:ℝ))
  have betaLarge := mul_le_mul_of_nonneg_right eb (Nat.cast_nonneg (α:=ℝ) n)
  exact_mod_cast (show ((bitSet w).card:ℝ) ≤ (⌊r*(n:ℝ)⌋₊:ℝ)+(⌊β*(n:ℝ)⌋₊:ℝ) by
    nlinarith only [size,q,b,betaLarge,room,r1])

theorem bounded_failure {n : ℕ} (hn : 0 < n) (r β η : ℝ)
    (r0 : 0 < r) (r1 : r < 1) (b0 : 0 < β) (b1 : β ≤ 1)
    (e0 : 0 < η) (e1 : η ≤ 1/8) (eg : η ≤ tolerance (r^2/5) (β/20)/20)
    (eb : η ≤ β/10) (er : η ≤ (1-r)/2) (room : 10 ≤ η*n) (cubic : 18 ≤ η^3*n)
    (large : 72*(6:ℝ)^4 ≤ (tolerance (r^2/5) (β/20))^3*(5*n+2))
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω)
    (Z : Ω → Host n → Bool) (D : Ω → Fin n → Bool)
    (zl : HasLaw ρ Z (fun _ => r/2)) (dl : HasLaw ρ D (fun _ => r)) :
    prob ρ (fun ω => ¬((bitSet (Z ω)).card ≤ ⌊r*n⌋₊+⌊β*n⌋₊ ∧
      middle hn (bitSet (Z ω)) (bitSet (D ω)) ⌊r*n⌋₊ ⌊β*n⌋₊)) ≤
      (2*(n:ℝ)+1)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1)/576)) := by
  classical
  let κ := η^3/54
  have k0 : 0 < κ := by dsimp [κ]; positivity
  have k1 : κ ≤ 1 := by
    have h := pow_le_one₀ e0.le (show η ≤ 1 by linarith) (n:=3)
    dsimp [κ]; linarith
  let E (w : Host n → Bool) := ¬Regular id (r/2) κ w
  let F (v : Fin n → Bool) := ¬Regular (offset hn) r κ v
  have vz := (zl E).trans_le (vertex_failure (n:=n) (r/2) κ (by positivity) (by linarith) k0 k1)
  have vd := (dl F).trans_le (colour_failure hn r κ r0.le r1.le k0 k1)
  have add : prob ρ (fun ω => ¬((bitSet (Z ω)).card ≤ ⌊r*n⌋₊+⌊β*n⌋₊ ∧
      middle hn (bitSet (Z ω)) (bitSet (D ω)) ⌊r*n⌋₊ ⌊β*n⌋₊)) ≤
      prob ρ (fun ω => E (Z ω))+prob ρ (fun ω => F (D ω)) := by
    unfold prob
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro ω _
    by_cases e : E (Z ω) <;> by_cases f : F (D ω)
    all_goals try (split_ifs <;> linarith [nn ω])
    have sz := size_from_regular hn r β η r0.le r1.le b1 e0 e1 eb room cubic (Z ω) (not_not.mp e)
    have good := KotzigMiddleReservoirFinite.from_regular r β η r0 r1 b0 b1 e0 e1 eg eb er
      hn room cubic large (Z ω) (D ω) (not_not.mp e) (not_not.mp f)
    simp [e,f,sz,good]
  dsimp [κ] at vz vd
  push_cast at vz vd
  linarith only [add,vz,vd]

theorem family_failure {n : ℕ} (hn : 0 < n) (A B : ℕ) (r β : ℝ)
    (r0 : 0 < r) (r1 : r < 1) (b0 : 0 < β) (b1 : β ≤ 1)
    (e0 : 0 < eta A B n) (e1 : eta A B n ≤ 1/8)
    (eg : eta A B n ≤ tolerance (r^2/5) (β/20)/20)
    (eb : eta A B n ≤ β/10) (er : eta A B n ≤ (1-r)/2)
    (room : 10 ≤ eta A B n*n) (cubic : 18 ≤ (eta A B n)^3*n)
    (large : 72*(6:ℝ)^4 ≤ (tolerance (r^2/5) (β/20))^3*(5*n+2))
    {I Ω : Type*} [Fintype I] [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω)
    (Z : I → Ω → Host n → Bool) (D : I → Ω → Fin n → Bool)
    (zl : ∀ i, HasLaw ρ (Z i) (fun _ => r/2)) (dl : ∀ i, HasLaw ρ (D i) (fun _ => r)) :
    prob ρ (fun ω => ∃ i, ¬((bitSet (Z i ω)).card ≤ ⌊r*n⌋₊+⌊β*n⌋₊ ∧
      middle hn (bitSet (Z i ω)) (bitSet (D i ω)) ⌊r*n⌋₊ ⌊β*n⌋₊)) ≤
      Fintype.card I*error A B n := by
  classical
  let bad (i : I) (ω : Ω) := ¬((bitSet (Z i ω)).card ≤ ⌊r*n⌋₊+⌊β*n⌋₊ ∧
    middle hn (bitSet (Z i ω)) (bitSet (D i ω)) ⌊r*n⌋₊ ⌊β*n⌋₊)
  have one (i : I) : prob ρ (bad i) ≤ error A B n := by
    simpa only [bad,error,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      bounded_failure hn r β (eta A B n) r0 r1 b0 b1 e0 e1 eg eb er room cubic large
        ρ nn (Z i) (D i) (zl i) (dl i)
  have bound := union_bound univ ρ (fun ω _ => nn ω) univ bad (error A B n) (fun i _ => by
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

theorem whp (A B L : ℕ) (ε : ℝ) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ r β : ℝ,
      1/(scale n:ℝ)^A ≤ r → r ≤ 1/2 → 1/(scale n:ℝ)^B ≤ β → β ≤ 1 →
      ∀ {I Ω : Type*} [Fintype I] [Fintype Ω], Fintype.card I ≤ (scale n)^L →
      ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
      ∀ (Z : I → Ω → Host n → Bool) (D : I → Ω → Fin n → Bool),
      (∀ i, HasLaw ρ (Z i) (fun _ => r/2)) → (∀ i, HasLaw ρ (D i) (fun _ => r)) →
      prob ρ (fun ω => ∃ i, ¬((bitSet (Z i ω)).card ≤ ⌊r*n⌋₊+⌊β*n⌋₊ ∧
        middle hn (bitSet (Z i ω)) (bitSet (D i ω)) ⌊r*n⌋₊ ⌊β*n⌋₊)) < ε := by
  filter_upwards [gates A B,(decay A B L).eventually_lt_const ε0] with n gate small
  intro hn r β rl ru bl bu I Ω _ _ count ρ nn Z D zl dl
  obtain ⟨r0,r1,b0,e0,e1,eg,eb,er,room,cubic,large⟩ := gate r β rl ru bl bu
  apply (family_failure hn A B r β r0 r1 b0 bu e0 e1 eg eb er room cubic large ρ nn Z D zl dl).trans_lt
  apply lt_of_le_of_lt _ small
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (error_nonneg A B n)

end KotzigLayeredReservoirProbability
