import research.KotzigInteriorBarePaths
import research.KotzigFixedNearScales

/-! # Missing-vertex density after selecting and shortening bare paths -/
namespace KotzigBarePathDensity
open Filter Topology KotzigThreshold KotzigThresholdFractions

def removed (n k C : ℕ) := n/(C*k)*(k-1)
noncomputable def missing (n k C : ℕ) : ℝ := ((removed n k C:ℝ)-1)/n

theorem bounds (C : ℕ) (C0 : 0 < C) : ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, k ≤ Nat.sqrt (scale n) → Nat.sqrt (scale n) < k+16680 →
    2 ≤ k ∧ 2 ≤ removed n k C ∧ (removed n k C:ℝ) ≤ (n:ℝ)/C ∧
      9/(10*(C:ℝ)) ≤ missing n k C ∧ missing n k C ≤ 1/(C:ℝ) := by
  have cr : (0:ℝ) < C := by exact_mod_cast C0
  filter_upwards [KotzigInteriorBarePaths.length_growth 40,
    (power_div_n 1).eventually_le_const (by positivity : (0:ℝ) < 1/(40*C)),
    eventually_ge_atTop (40*C)] with n long small big
  intro k upper close
  have kl := long k close
  have k0 : 0 < k := by omega
  have n0 : 0 < n := by omega
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  have kr : (40:ℝ) ≤ k := by exact_mod_cast (show 40 ≤ k by omega)
  have ku : k ≤ scale n := by have sq := Nat.sqrt_le (scale n); nlinarith
  have kD : (k:ℝ) ≤ scale n := by exact_mod_cast ku
  have D : (scale n:ℝ) ≤ (n:ℝ)/(40*C) := by
    have h := (div_le_iff₀ nr).mp small
    simpa only [pow_one,one_div_mul_eq_div] using h
  let M := n/(C*k)
  have lo : n < (M+1)*(C*k) := by
    have rem := Nat.mod_lt n (Nat.mul_pos C0 k0)
    have eq := Nat.div_add_mod n (C*k)
    dsimp only [M]
    nlinarith only [rem,eq]
  have loR : (n:ℝ) < ((M:ℝ)+1)*((C:ℝ)*k) := by exact_mod_cast lo
  have hiR : (M:ℝ)*((C:ℝ)*k) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (C*k)
  have cost : (M:ℝ)*k ≤ (n:ℝ)/C := (le_div_iff₀ cr).mpr (by nlinarith only [hiR])
  have lower : (n:ℝ)/C-k ≤ (M:ℝ)*k := by
    have h : (n:ℝ)/C ≤ (M:ℝ)*k+k := (div_le_iff₀ cr).mpr (by nlinarith only [loR])
    linarith only [h]
  have paths : (M:ℝ) ≤ (n:ℝ)/(40*C) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have a := mul_le_mul_of_nonneg_left kr (show (0:ℝ) ≤ M by positivity)
    nlinarith only [a,hiR,cr]
  have product : removed n k C+M=M*k := by
    change M*(k-1)+M=M*k
    calc
      _ = M*(k-1+1) := by ring
      _ = _ := congrArg (M*·) (by omega)
  have productR : (removed n k C:ℝ)+(M:ℝ)=(M:ℝ)*k := by exact_mod_cast product
  have bigR : (40:ℝ)*C ≤ n := by exact_mod_cast big
  have one : (1:ℝ) ≤ (n:ℝ)/(20*C) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [bigR,cr])
  have arithmetic : (n:ℝ)/C-n/(40*C)-n/(40*C)-n/(20*C)=(9/(10*(C:ℝ)))*n := by ring
  have delta : (9/(10*(C:ℝ)))*n ≤ (removed n k C:ℝ)-1 := by
    linarith only [lower,kD,D,paths,productR,one,arithmetic]
  have positive : 0 < (removed n k C:ℝ)-1 := lt_of_lt_of_le (by positivity) delta
  have atLeast : 2 ≤ removed n k C := by exact_mod_cast (show (1:ℝ) < removed n k C by linarith)
  refine ⟨by omega,atLeast,by linarith only [cost,productR,Nat.cast_nonneg (α:=ℝ) M],?_,?_⟩
  · exact (le_div_iff₀ nr).mpr delta
  · apply (div_le_iff₀ nr).mpr
    rw [one_div_mul_eq_div]
    have nonneg : (0:ℝ) ≤ M := Nat.cast_nonneg M
    linarith only [cost,productR,nonneg]

end KotzigBarePathDensity
