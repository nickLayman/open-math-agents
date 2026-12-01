import research.KotzigAlmostCoverProbability

/-! # Rounded matching loss and the almost-cover palette budget -/
namespace KotzigAlmostCoverBudget
open Filter Topology KotzigThreshold KotzigThresholdFractions

def loss (h l : ℕ) : ℕ := h/(100*(l+1)^2)
def capacity (m h l : ℕ) : ℕ := m+3*l*loss h l

theorem counts (m h l : ℕ) :
    m+l*(3*loss h l) ≤ capacity m h l ∧
    loss h l*(100*(l+1)^2) ≤ h := by
  constructor
  · simp [capacity,mul_comm,mul_left_comm]
  · exact Nat.div_mul_le_self ..

theorem floors (n q δ : ℕ) (n0 : 0 < n) :
    ⌊((q:ℝ)/n)*n⌋₊=q ∧ ⌊((δ:ℝ)/n)*n⌋₊=δ := by
  have ne : (n:ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  simp [div_mul_cancel₀ _ ne]

theorem palette (n m h l : ℕ) (n0 : 0 < n) (c t : ℝ)
    (connector : c*n ≤ (h:ℝ)/4) (deviation : t*(2*l+1)*n ≤ (h:ℝ)/8) :
    (((l+1)*capacity m h l:ℕ):ℝ)+
      ((2*l*((capacity m h l:ℕ):ℝ)/n+c)+2*t*(2*l+1))*n ≤
      ((m*(3*l+7)+h:ℕ):ℝ) := by
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  have d0 : (0:ℝ) ≤ loss h l := Nat.cast_nonneg _
  have lr : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have mr : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hr : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have count : (loss h l:ℝ)*(100*(l+1)^2) ≤ h := by exact_mod_cast (counts m h l).2
  have coeff : (4:ℝ)*(9*l^2+3*l) ≤ 100*(l+1)^2 := by nlinarith
  have small := mul_le_mul_of_nonneg_right coeff d0
  have overhead : (9*(l:ℝ)^2+3*l)*loss h l ≤ (h:ℝ)/4 := by nlinarith only [small,count]
  have eq : (((l+1)*capacity m h l:ℕ):ℝ)+
      ((2*l*((capacity m h l:ℕ):ℝ)/n+c)+2*t*(2*l+1))*n =
      (3*l+1)*(m:ℝ)+(9*l^2+3*l)*loss h l+c*n+2*(t*(2*l+1)*n) := by
    push_cast
    simp only [capacity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  rw [eq]
  push_cast
  nlinarith only [overhead,connector,deviation,mr,hr]

/-- The rounded loss keeps an inverse-threshold-power density even when
the number of layers grows. -/
theorem loss_lower (A : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ h l : ℕ,
    n/(scale n)^A ≤ h → l ≤ scale n →
      n/(scale n)^(A+3) ≤ loss h l ∧
      1/(scale n:ℝ)^(A+4) ≤ (loss h l:ℝ)/n := by
  filter_upwards [scale_tendsto.eventually_ge_atTop 400,fraction_bounds (A+3)] with n large frac
  intro h l lower layers
  have den : 100*(l+1)^2 ≤ (scale n)^3 := by
    have step : (l+1)^2 ≤ 4*(scale n)^2 := by nlinarith
    have growth := Nat.mul_le_mul_right ((scale n)^2) large
    nlinarith only [step,growth]
  have bound : n/(scale n)^(A+3) ≤ loss h l := by
    have hd := Nat.div_le_div lower den (by positivity : 100*(l+1)^2 ≠ 0)
    simpa only [Nat.div_div_eq_div_mul,← pow_add,loss] using hd
  refine ⟨bound,?_⟩
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have D2 : (2:ℝ) ≤ scale n := by exact_mod_cast (show 2 ≤ scale n by omega)
  have first : 1/(scale n:ℝ)^(A+4) ≤ 1/(2*(scale n:ℝ)^(A+3)) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [show A+4=(A+3)+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_right D2 (by positivity) |>.trans_eq (by ring)
  exact first.trans (frac.1.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast bound) (Nat.cast_nonneg n)))

theorem density_upper (n m h l : ℕ) (n0 : 0 < n) (small : m ≤ n/4) (slack : h ≤ n) :
    (capacity m h l:ℝ)/n ≤ 1/2 ∧ (loss h l:ℝ)/n ≤ 1 := by
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  have mr : (m:ℝ)*4 ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right 4 small).trans (Nat.div_mul_le_self n 4)
  have hr : (h:ℝ) ≤ n := by exact_mod_cast slack
  have dr : (0:ℝ) ≤ loss h l := Nat.cast_nonneg _
  have count : (loss h l:ℝ)*(100*(l+1)^2) ≤ h := by exact_mod_cast (counts m h l).2
  have coeff : (l:ℝ) ≤ (l+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) l]
  have prod := mul_le_mul_of_nonneg_right coeff dr
  have den : (1:ℝ) ≤ 100*(l+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) l]
  have dsmall := mul_le_mul_of_nonneg_right den dr
  constructor
  · apply (div_le_iff₀ nr).mpr
    simp only [capacity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [mr,hr,count,prod]
  · apply (div_le_iff₀ nr).mpr
    nlinarith only [count,dsmall,hr]

end KotzigAlmostCoverBudget
