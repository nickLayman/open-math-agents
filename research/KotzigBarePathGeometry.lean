import research.KotzigBarePathDensity
import research.KotzigCaseACoreScales

/-! # Core size and retained-density gates for Case B -/
namespace KotzigBarePathGeometry
open Filter Topology KotzigThreshold KotzigThresholdFractions KotzigCaseANearScales
  KotzigBarePathDensity

theorem sizes (C : ℕ) (C400 : 400 ≤ C) : ∀ᶠ n : ℕ in atTop,
    ∀ k N : ℕ, k ≤ Nat.sqrt (scale n) → Nat.sqrt (scale n) < k+16680 →
      N+removed n k C=n+1 →
      2 ≤ k ∧ (n:ℝ)/2 ≤ N ∧ N ≤ n ∧ 4*(d n)^2 ≤ N ∧
        (N:ℝ)=(1-missing n k C)*n ∧
        9/(10*(C:ℝ)) ≤ missing n k C ∧ missing n k C ≤ 1/(C:ℝ) := by
  have C0 : 0 < C := by omega
  have cr : (400:ℝ) ≤ C := by exact_mod_cast C400
  filter_upwards [bounds C C0,(n_div_power 256).eventually_ge_atTop 8,
    eventually_ge_atTop 1] with n bound grow n1
  intro k N upper close count
  obtain ⟨k2,r2,ru,lo,hi⟩ := bound k upper close
  have nr : (0:ℝ) < n := by exact_mod_cast n1
  have countR : (N:ℝ)+(removed n k C:ℝ)=(n:ℝ)+1 := by exact_mod_cast count
  have small : (removed n k C:ℝ) ≤ (n:ℝ)/2 := ru.trans
    (div_le_div_of_nonneg_left nr.le (by norm_num) (by linarith : (2:ℝ) ≤ C))
  have half : (n:ℝ)/2 ≤ N := by linarith only [small,countR]
  have order : 4*(d n)^2 ≤ N := by
    have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
    have h := (le_div_iff₀ (pow_pos D0 256)).mp grow
    have eq : (d n:ℝ)^2=(scale n:ℝ)^256 := by simp only [d,Nat.cast_pow,← pow_mul]
    have result : 4*(d n:ℝ)^2 ≤ N := by rw [eq]; linarith only [h,half]
    exact_mod_cast result
  refine ⟨k2,half,by omega,order,?_,lo,hi⟩
  dsimp only [missing]
  field_simp
  nlinarith only [countR]

theorem retained (n k C R S : ℕ) (C400 : 400 ≤ C)
    (original : n/100 < R) (count : S+removed n k C=R)
    (small : (removed n k C:ℝ) ≤ (n:ℝ)/C) : (1/200:ℝ)*n ≤ S := by
  have cr : (400:ℝ) ≤ C := by exact_mod_cast C400
  have lo : n < R*100 := by omega
  have loR : (n:ℝ) < (R:ℝ)*100 := by exact_mod_cast lo
  have countR : (S:ℝ)+(removed n k C:ℝ)=(R:ℝ) := by exact_mod_cast count
  have bound : (removed n k C:ℝ) ≤ (n:ℝ)/400 := small.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) cr)
  linarith only [loR,countR,bound,Nat.cast_nonneg (α:=ℝ) n]

theorem density_gates (C : ℕ) (C400 : 400 ≤ C) (e : ℝ)
    (lower : 9/(10*(C:ℝ)) ≤ e) :
    0 ≤ e ∧ 1/(1000*(C:ℝ)) < (1/200:ℝ)/4 ∧
    1/(1000*(C:ℝ)) ≤ e/2 ∧ 1/(1000*(C:ℝ)) ≤ (1/10:ℝ)*e ∧
    3*(1/(C:ℝ))/4 ≤ (1-(1/10:ℝ))*e := by
  have cr : (400:ℝ) ≤ C := by exact_mod_cast C400
  have c0 : (0:ℝ) < C := by linarith
  have positive : 0 < 9/(10*(C:ℝ)) := by positivity
  have scaled := (div_le_iff₀ (by positivity : (0:ℝ) < 10*C)).mp lower
  refine ⟨positive.le.trans lower,?_,?_,?_,?_⟩
  · apply (div_lt_iff₀ (by positivity)).mpr
    norm_num
    linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [scaled]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [scaled]
  · have eq : 3*(1/(C:ℝ))/4=3/(4*(C:ℝ)) := by ring
    rw [eq]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [scaled]

end KotzigBarePathGeometry
