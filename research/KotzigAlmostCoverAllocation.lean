import research.KotzigAlmostCoverBudget

/-! # Explicit density costs of the rounded almost-cover construction -/
namespace KotzigAlmostCoverAllocation
open KotzigAlmostCoverBudget

theorem load (m s l : ℕ) :
    (((l+1)*capacity m s l:ℕ):ℝ) ≤ ((m*(3*l+7):ℕ):ℝ)/3+3*(s:ℝ)/100 := by
  have lr : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have mr : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have dr : (0:ℝ) ≤ loss s l := Nat.cast_nonneg _
  have count : (loss s l:ℝ)*(100*(l+1)^2) ≤ s := by exact_mod_cast (counts m s l).2
  have coeff : (100:ℝ)*l*(l+1) ≤ 100*(l+1)^2 := by nlinarith only [lr]
  have small := mul_le_mul_of_nonneg_right coeff dr
  have overhead : 3*(l:ℝ)*(l+1)*loss s l ≤ 3*(s:ℝ)/100 := by nlinarith only [small,count]
  simp only [capacity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  nlinarith only [overhead,mr]

theorem density_load {n m s l : ℕ} (ε ξ : ℝ)
    (paths : ((m*(3*l+7):ℕ):ℝ) ≤ ε*n) (slack : (s:ℝ) ≤ ξ*n) :
    (((l+1)*capacity m s l:ℕ):ℝ) ≤ (ε/3+3*ξ/100)*n := by
  have h := load m s l
  linarith only [h,paths,slack]

theorem gates {n m s l : ℕ} (n0 : 0 < n) (ε ξ p a d : ℝ)
    (paths : ((m*(3*l+7):ℕ):ℝ) ≤ ε*n) (slack : (s:ℝ) ≤ ξ*n)
    (vertex : p+ε/6+3*ξ/200 ≤ a) (colour : 2*ε/3+3*ξ/50 ≤ d)
    (repletion : 8*ε/3+6*ξ/25 < p^2) :
    p+l*((capacity m s l:ℝ)/n/2) ≤ a ∧
      (2*l)*(capacity m s l:ℝ)/n ≤ d ∧
      ((8*((l+1)*capacity m s l):ℕ):ℝ) < p^2*n := by
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  have full := density_load ε ξ paths slack
  have lower : (l:ℝ)*capacity m s l ≤ (((l+1)*capacity m s l:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (capacity m s l) (Nat.le_succ l)
  have v := mul_le_mul_of_nonneg_right vertex nr.le
  have c := mul_le_mul_of_nonneg_right colour nr.le
  have rich := mul_lt_mul_of_pos_right repletion nr
  refine ⟨?_,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_right nr).mp
    have eq : (p+l*((capacity m s l:ℝ)/n/2))*n=p*n+l*(capacity m s l:ℝ)/2 := by
      field_simp
    rw [eq]
    linarith only [full,lower,v]
  · apply (div_le_iff₀ nr).mpr
    linarith only [full,lower,c]
  · push_cast
    push_cast at full
    nlinarith only [full,rich]

theorem connector {n s l : ℕ} (ξ : ℝ) (ξ0 : 0 ≤ ξ) (slack : ξ*n/2 ≤ (s:ℝ)) :
    (ξ/16)*n ≤ (s:ℝ)/4 ∧
      (ξ/(128*((l:ℝ)+1)))*(2*l+1)*n ≤ (s:ℝ)/8 := by
  have lr : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have nr : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have product := mul_nonneg ξ0 nr
  have ratio : (ξ/(128*((l:ℝ)+1)))*(2*l+1) ≤ ξ/64 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [ξ0]
  have bound := mul_le_mul_of_nonneg_right ratio nr
  exact ⟨by linarith only [slack,product],by linarith only [bound,slack,product]⟩

theorem fixed_gates {n m s l : ℕ} (n0 : 0 < n) (ε ξ p : ℝ)
    (ε0 : 0 ≤ ε) (p0 : 0 < p) (p1 : p ≤ 1)
    (coverage : ε ≤ p^2/4) (small : ξ ≤ ε/1000)
    (paths : ((m*(3*l+7):ℕ):ℝ) ≤ ε*n) (slack : (s:ℝ) ≤ ξ*n) :
    p+l*((capacity m s l:ℝ)/n/2) ≤ 2*p ∧
      (2*l)*(capacity m s l:ℝ)/n ≤ 3*ε/4 ∧
      ((8*((l+1)*capacity m s l):ℕ):ℝ) < p^2*n := by
  have sq : p^2 ≤ p := by nlinarith only [p0,p1]
  apply gates n0 ε ξ p (2*p) (3*ε/4) paths slack
  · linarith only [small,coverage,sq,p0]
  · linarith only [small,ε0]
  · have positive := sq_pos_of_pos p0
    linarith only [small,coverage,positive]

end KotzigAlmostCoverAllocation
