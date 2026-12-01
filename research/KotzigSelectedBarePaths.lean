import research.KotzigPathParameters

/-! # Choosing a smaller bare-path family for the fixed density hierarchy -/
namespace KotzigSelectedBarePaths
open Filter Topology KotzigThreshold KotzigThresholdFractions

theorem available (n k C : ℕ) (k0 : 0 < k) (large : 6400 ≤ C) :
    n/(C*k) ≤ n/(6400*k) :=
  Nat.div_le_div_left (Nat.mul_le_mul_right k large) (by omega)

theorem restrict {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {N M k : ℕ} (count : M ≤ N) (Q : Fin N → Fin (k+1) → V)
    (inj : ∀ a i b j, Q a i=Q b j → a=b ∧ i=j)
    (adj : ∀ a (j : Fin k), G.Adj (Q a j.castSucc) (Q a j.succ))
    (bare : ∀ a (j : Fin (k+1)), 0 < j.val → j.val < k → G.degree (Q a j)=2) :
    ∃ P : Fin M → Fin (k+1) → V,
      (∀ a i b j, P a i=P b j → a=b ∧ i=j) ∧
      (∀ a (j : Fin k), G.Adj (P a j.castSucc) (P a j.succ)) ∧
      (∀ a (j : Fin (k+1)), 0 < j.val → j.val < k → G.degree (P a j)=2) := by
  let e := Fin.castLEEmb count
  refine ⟨fun a => Q (e a),?_,fun a => adj (e a),fun a => bare (e a)⟩
  intro a i b j h
  obtain ⟨eq,ij⟩ := inj _ _ _ _ h
  exact ⟨e.injective eq,ij⟩

theorem growth (C M : ℕ) (C0 : 0 < C) : ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → k ≤ Nat.sqrt (scale n) → M ≤ n/(C*k) := by
  filter_upwards [(quotient 2).eventually_ge_atTop M,
    scale_tendsto.eventually_ge_atTop C] with n count large
  intro k k0 upper
  have ku : k ≤ scale n := by have sq := Nat.sqrt_le (scale n); nlinarith
  have den : C*k ≤ (scale n)^2 := by nlinarith
  have bound := (Nat.le_div_iff_mul_le (pow_pos (scale_pos n) 2)).mp count
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos C0 k0)).mpr
  exact (Nat.mul_le_mul_left M den).trans bound

theorem fraction (n k C : ℕ) (n0 : 0 < n) (k0 : 0 < k) (C0 : 0 < C)
    (count : 0 < n/(C*k)) :
    1/(2*(C:ℝ)) ≤ ((n/(C*k):ℕ):ℝ)*k/n ∧
      ((n/(C*k):ℕ):ℝ)*k/n ≤ 1/(C:ℝ) := by
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  have cr : (0:ℝ) < C := by exact_mod_cast C0
  have kr : (0:ℝ) < k := by exact_mod_cast k0
  have low : n < (n/(C*k)+1)*(C*k) := by
    have rem := Nat.mod_lt n (Nat.mul_pos C0 k0)
    have eq := Nat.div_add_mod n (C*k)
    nlinarith
  have lo : (n:ℝ) < ((n/(C*k):ℕ)+1)*((C:ℝ)*k) := by exact_mod_cast low
  have hi : ((n/(C*k):ℕ):ℝ)*((C:ℝ)*k) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (C*k)
  have qr : (1:ℝ) ≤ (n/(C*k):ℕ) := by exact_mod_cast count
  have prod := mul_le_mul_of_nonneg_right qr (mul_nonneg cr.le kr.le)
  constructor
  · apply (div_le_div_iff₀ (by positivity : (0:ℝ) < 2*C) nr).mpr
    nlinarith only [lo,prod]
  · apply (div_le_div_iff₀ nr cr).mpr
    nlinarith only [hi]

/-- The number of selected paths, as a fraction of the host order, tends
uniformly to zero over all catalogue-admissible lengths. -/
theorem sparse (C : ℕ) (C0 : 0 < C) (ε : ℝ) (ε0 : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, Nat.sqrt (scale n) < k+8340 → ((n/(C*k):ℕ):ℝ)/n < ε := by
  filter_upwards [KotzigPathParameters.length_growth ⌈1/ε⌉₊,eventually_ge_atTop 1] with n large n1
  intro k close
  have kl := large k close
  have k0 : 0 < k := by omega
  have kr : (0:ℝ) < k := by exact_mod_cast k0
  have nr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have realLarge : 1/ε < (k:ℝ) := (Nat.le_ceil (1/ε)).trans_lt (by exact_mod_cast kl)
  have ek : 1 < ε*(k:ℝ) := by
    have := (div_lt_iff₀ ε0).mp realLarge
    nlinarith only [this]
  have basic := Nat.div_mul_le_self n (C*k)
  have ck : k ≤ C*k := by nlinarith
  have bound : ((n/(C*k):ℕ):ℝ)*(k:ℝ) ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left (n/(C*k)) ck).trans basic
  have part : ((n/(C*k):ℕ):ℝ)/n ≤ 1/(k:ℝ) := (div_le_div_iff₀ nr kr).mpr (by simpa using bound)
  exact part.trans_lt ((div_lt_iff₀ kr).mpr ek)

end KotzigSelectedBarePaths
