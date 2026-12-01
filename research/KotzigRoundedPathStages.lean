import research.KotzigPathDensityHierarchy
import research.KotzigInteriorBarePaths

/-! # Uniform rounding of the stage counts over admissible path lengths -/
namespace KotzigRoundedPathStages
open Filter Topology KotzigThreshold KotzigPathStageCounts

theorem rounding (ξ a : ℝ) (ξ0 : 0 < ξ) (a0 : 0 < a) : ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → k ≤ Nat.sqrt (scale n) →
    let s := ⌊ξ*n⌋₊
    let m := 3*(⌊a*n⌋₊/(3*k))
    k ≤ s ∧ 0 < m ∧ 3 ∣ m ∧ a*n/2 ≤ (m*k:ℕ) ∧ (m*k:ℕ) ≤ a*n := by
  filter_upwards [(power_div_n 1).eventually_le_const ξ0,
    (power_div_n 1).eventually_le_const (by positivity : (0:ℝ) < a/12),
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually_ge_atTop (4/a),
    eventually_ge_atTop 1] with n ξbound abound big n1
  intro k k0 upper s m
  have nr : (0:ℝ) < n := by exact_mod_cast n1
  have ku : k ≤ scale n := by have sq := Nat.sqrt_le (scale n); nlinarith
  have kr : (k:ℝ) ≤ scale n := by exact_mod_cast ku
  have ξD : (scale n:ℝ) ≤ ξ*n := by
    apply (div_le_iff₀ nr).mp
    simpa only [pow_one] using ξbound
  have aD : (scale n:ℝ) ≤ a*n/12 := by
    have h := (div_le_iff₀ nr).mp abound
    simpa only [pow_one,div_mul_eq_mul_div] using h
  have an : 4 ≤ a*(n:ℝ) := by
    have h := (div_le_iff₀ a0).mp big
    linarith only [h]
  obtain ⟨hi,lo,dvd⟩ := absorber_rounding ⌊a*n⌋₊ k k0
  change m*k ≤ ⌊a*n⌋₊ at hi
  change ⌊a*n⌋₊ < m*k+3*k at lo
  have floorLow := Nat.lt_floor_add_one (a*(n:ℝ))
  have loR : (⌊a*n⌋₊:ℝ) < (m*k:ℕ)+3*(k:ℝ) := by exact_mod_cast lo
  have lower : a*n/2 ≤ ((m*k:ℕ):ℝ) := by linarith only [floorLow,loR,kr,aD,an]
  have upperR : ((m*k:ℕ):ℝ) ≤ a*n :=
    (Nat.cast_le.mpr hi).trans (Nat.floor_le (mul_nonneg a0.le nr.le))
  refine ⟨Nat.le_floor (kr.trans ξD),?_,dvd,lower,upperR⟩
  by_contra h
  have eq : m=0 := by omega
  simp only [eq,zero_mul,Nat.cast_zero] at lower
  linarith only [lower,an]

theorem selected_lower (C : ℕ) (C0 : 0 < C) : ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → k ≤ Nat.sqrt (scale n) →
      (3/(4*(C:ℝ)))*n ≤ ((n/(C*k)*k:ℕ):ℝ) := by
  have cr : (0:ℝ) < C := by exact_mod_cast C0
  filter_upwards [(power_div_n 1).eventually_le_const (by positivity : (0:ℝ) < 1/(4*C)),
    eventually_ge_atTop 1] with n small n1
  intro k k0 upper
  have nr : (0:ℝ) < n := by exact_mod_cast n1
  have ku : k ≤ scale n := by have sq := Nat.sqrt_le (scale n); nlinarith
  have kr : (k:ℝ) ≤ scale n := by exact_mod_cast ku
  have D : (scale n:ℝ) ≤ (n:ℝ)/(4*C) := by
    have h := (div_le_iff₀ nr).mp small
    simpa only [pow_one,one_div_mul_eq_div] using h
  have kc := (le_div_iff₀ (by positivity : (0:ℝ) < 4*C)).mp (kr.trans D)
  have rem := Nat.mod_lt n (Nat.mul_pos C0 k0)
  have eq := Nat.div_add_mod n (C*k)
  have low : n < (n/(C*k)+1)*(C*k) := by nlinarith only [rem,eq]
  have loR : (n:ℝ) < (((n/(C*k):ℕ):ℝ)+1)*((C:ℝ)*k) := by exact_mod_cast low
  have bound : (3*(n:ℝ))/(4*C) ≤ ((n/(C*k):ℕ):ℝ)*k := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [loR,kc]
  simpa only [Nat.cast_mul,div_mul_eq_mul_div] using bound

theorem partition {n M m₂ m₃ s k C : ℕ} (k0 : 0 < k) (C0 : 0 < C)
    (ξ a : ℝ) (hierarchy : 6*ξ+a ≤ 1/(4*(C:ℝ)))
    (selected : (3/(4*(C:ℝ)))*n ≤ ((M*k:ℕ):ℝ))
    (small : m₂*k ≤ 6*s) (slack : (s:ℝ) ≤ ξ*n)
    (absorbing : ((m₃*k:ℕ):ℝ) ≤ a*n) :
    m₂+m₃ ≤ M ∧ (M-m₂-m₃)+m₂+m₃=M ∧
      (1/(2*(C:ℝ)))*n ≤ (((M-m₂-m₃)*k:ℕ):ℝ) := by
  have nr : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have cr : (0:ℝ) < C := by exact_mod_cast C0
  have cost : ((m₂*k:ℕ):ℝ)+((m₃*k:ℕ):ℝ) ≤ (1/(4*(C:ℝ)))*n := by
    have smallR : ((m₂*k:ℕ):ℝ) ≤ 6*(s:ℝ) := by exact_mod_cast small
    have bound := mul_le_mul_of_nonneg_right hierarchy nr
    nlinarith only [smallR,slack,absorbing,bound]
  have gap : (1/(4*(C:ℝ)))*n ≤ (3/(4*(C:ℝ)))*n := by
    apply mul_le_mul_of_nonneg_right _ nr
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have room : m₂+m₃ ≤ M := by
    have h : (m₂+m₃)*k ≤ M*k := by
      rw [Nat.add_mul]
      exact_mod_cast cost.trans (gap.trans selected)
    exact Nat.le_of_mul_le_mul_right h k0
  have sum : (M-m₂-m₃)+m₂+m₃=M := by omega
  have count : ((M-m₂-m₃)*k:ℕ)+m₂*k+m₃*k=M*k := by
    simpa only [Nat.add_mul] using congrArg (·*k) sum
  have countR : (((M-m₂-m₃)*k:ℕ):ℝ)+((m₂*k:ℕ):ℝ)+((m₃*k:ℕ):ℝ)=((M*k:ℕ):ℝ) := by exact_mod_cast count
  refine ⟨room,sum,?_⟩
  have identity : (3/(4*(C:ℝ)))*n-(1/(4*(C:ℝ)))*n=(1/(2*(C:ℝ)))*n := by ring
  linarith only [cost,selected,countR,identity]

end KotzigRoundedPathStages
