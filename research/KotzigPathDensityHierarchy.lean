import research.KotzigPathStageCounts
import research.KotzigSmallCoverUniform
import research.KotzigAbsorbingUniform

/-! # Fixed densities meeting the small-cover and absorbing budgets -/
namespace KotzigPathDensityHierarchy
open KotzigPathStageCounts

noncomputable def absorbFraction (η : ℝ) : ℝ := η^1500*η^694/1000000000000
noncomputable def coverDensity (η : ℝ) : ℝ := absorbFraction η/10000
noncomputable def slackDensity (β : ℝ) : ℝ := β^5/1000000

theorem densities (η : ℝ) (η0 : 0 < η) (η1 : η ≤ 1) :
    0 < absorbFraction η ∧ absorbFraction η ≤ η/1000000000000 ∧
      0 < coverDensity η ∧ coverDensity η ≤ 1 := by
  have p : 0 < η^1500*η^694 := mul_pos (pow_pos η0 _) (pow_pos η0 _)
  have a : η^1500 ≤ η := by
    simpa only [pow_one] using pow_le_pow_of_le_one η0.le η1 (by decide : 1 ≤ 1500)
  have b : η^694 ≤ 1 := pow_le_one₀ η0.le η1
  have bound : η^1500*η^694 ≤ η := by
    exact (mul_le_mul a b (pow_nonneg η0.le _) η0.le).trans_eq (mul_one η)
  have lo : 0 < absorbFraction η := div_pos p (by norm_num)
  have hi : absorbFraction η ≤ η/1000000000000 := div_le_div_of_nonneg_right bound (by norm_num)
  refine ⟨lo,hi,div_pos lo (by norm_num),?_⟩
  unfold coverDensity
  linarith only [hi,η1]

theorem small_gates {n s k : ℕ} (n0 : 0 < n) (β : ℝ) (β0 : 0 < β) (β1 : β ≤ 1)
    (large : 24 ≤ k) (slack : k ≤ s) (res : k%12=7)
    (density : (s:ℝ) ≤ slackDensity β*n) :
    let m := smallCount s k
    let r := (k-3)/4
    s ≤ m*r ∧ (m*r:ℕ) ≤ (β/2)*(n:ℝ)/4 ∧
      (8*m*(r+1):ℕ) < (β/2)^2*(n:ℝ) ∧
      (7*m*(r+1):ℕ) ≤ (β/2)^5*(n:ℝ)/128 := by
  intro m r
  obtain ⟨_,_,_,count,room⟩ := small_counts s k large slack res
  change s ≤ m*r at count
  change m*(r+1) ≤ 2*s at room
  have q0 : (0:ℝ) < n := by exact_mod_cast n0
  have roomR : (m:ℝ)*(r+1) ≤ 2*s := by exact_mod_cast room
  have smallR : (m:ℝ)*r ≤ 2*s := by
    have mul : m*r ≤ m*(r+1) := Nat.mul_le_mul_left m (by omega)
    exact_mod_cast mul.trans room
  have toβ : β^5 ≤ β := by
    simpa only [pow_one] using pow_le_pow_of_le_one β0.le β1 (by decide : 1 ≤ 5)
  have toSq : β^5 ≤ β^2 := pow_le_pow_of_le_one β0.le β1 (by decide : 2 ≤ 5)
  have linear := mul_le_mul_of_nonneg_right toβ q0.le
  have quadratic := mul_le_mul_of_nonneg_right toSq q0.le
  have positive : 0 < β^2*n := mul_pos (pow_pos β0 _) q0
  change (s:ℝ) ≤ (β^5/1000000)*n at density
  refine ⟨count,?_,?_,?_⟩ <;> push_cast
  · nlinarith only [smallR,density,linear]
  · nlinarith only [roomR,density,quadratic,positive]
  · nlinarith only [roomR,density]

theorem absorber_gates {n m r h : ℕ} (η : ℝ) (η0 : 0 < η) (η1 : η ≤ 1)
    (pieces : m*(r+1)=3*h)
    (upper : ((m*(695*(r+1)):ℕ):ℝ) ≤ absorbFraction η*n) :
    (3*h:ℕ) ≤ η*(n:ℝ)/4 ∧ (m*(r+2):ℕ) ≤ η*(n:ℝ)/4 ∧
      ((m*(r+2)+4*h+2194*(3*h):ℕ):ℝ) ≤ η^1500*η^694*n/80000000 := by
  obtain ⟨fractionPos,fractionBound,_,_⟩ := densities η η0 η1
  have total : m*(695*(r+1))=2085*h := by nlinarith only [pieces]
  have count : m ≤ 3*h := by nlinarith only [pieces]
  have longer : m*(r+2) ≤ 6*h := by nlinarith only [pieces,count]
  have colours : (3*h:ℕ) ≤ m*(695*(r+1)) := by omega
  have vertices : m*(r+2) ≤ m*(695*(r+1)) := by omega
  have cap := mul_le_mul_of_nonneg_right fractionBound (Nat.cast_nonneg (α:=ℝ) n)
  have ηn := mul_nonneg η0.le (Nat.cast_nonneg (α:=ℝ) n)
  have pal : ((3*h:ℕ):ℝ) ≤ absorbFraction η*n := by
    apply le_trans _ upper
    exact_mod_cast colours
  have vert : ((m*(r+2):ℕ):ℝ) ≤ absorbFraction η*n := by
    apply le_trans _ upper
    exact_mod_cast vertices
  have cost : ((m*(r+2)+4*h+2194*(3*h):ℕ):ℝ) ≤ 4*((m*(695*(r+1)):ℕ):ℝ) := by
    exact_mod_cast absorber_budget m r h pieces
  refine ⟨by linarith only [pal,cap,ηn],by linarith only [vert,cap,ηn],?_⟩
  have prod := mul_nonneg (mul_nonneg (pow_nonneg η0.le 1500) (pow_nonneg η0.le 694))
    (Nat.cast_nonneg (α:=ℝ) n)
  change ((m*(695*(r+1)):ℕ):ℝ) ≤ (η^1500*η^694/1000000000000)*n at upper
  linarith only [cost,upper,prod]

theorem absorber_capacity {n m r h : ℕ} (η : ℝ)
    (pieces : m*(r+1)=3*h)
    (lower : absorbFraction η*n/2 ≤ ((m*(695*(r+1)):ℕ):ℝ)) :
    2*coverDensity η*n ≤ (h:ℝ) := by
  have total : m*(695*(r+1))=2085*h := by nlinarith only [pieces]
  rw [total] at lower
  push_cast at lower
  unfold coverDensity
  linarith only [lower,Nat.cast_nonneg (α:=ℝ) h]

theorem budgets (η ε : ℝ) (η0 : 0 < η) (η1 : η ≤ 1) (small : η ≤ ε) :
    let a := absorbFraction η
    let β := coverDensity η
    let ξ := slackDensity β
    0 < ξ ∧ ξ ≤ ε/1000 ∧ 6*ξ+a ≤ ε/4 ∧ ξ/16+β+η ≤ 2*η ∧ 5*ξ ≤ β/4 := by
  intro a β ξ
  obtain ⟨a0,ab,β0,β1⟩ := densities η η0 η1
  have power : β^5 ≤ β := by
    simpa only [pow_one] using pow_le_pow_of_le_one β0.le β1 (by decide : 1 ≤ 5)
  have lower : 0 < ξ := div_pos (pow_pos β0 _) (by norm_num)
  have bound : ξ ≤ β/1000000 := div_le_div_of_nonneg_right power (by norm_num)
  have equation : 10000*β=a := by dsimp [β,a,coverDensity]; ring
  change a ≤ η/1000000000000 at ab
  refine ⟨lower,?_,?_,?_,?_⟩ <;> linarith only [bound,equation,ab,η0,small,β0]

end KotzigPathDensityHierarchy
