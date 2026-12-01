import research.KotzigSelectedBarePaths

/-! # Admissible bare paths whose endpoints also have degree two
Retaining 4170 edges at either end avoids changing leaf adjacency when a
selected path is later replaced by a shortcut. The new length has the same
congruences, since 8340 is divisible by both 12 and 695.
-/
namespace KotzigInteriorBarePaths
open Filter Topology KotzigThreshold

theorem lengths (k : ℕ) (large : 16680 ≤ k) (res : k%12=7) (dvd : 695 ∣ k) :
    0 < k-8340 ∧ (k-8340)%12=7 ∧ 695 ∣ k-8340 ∧ k ≤ 2*(k-8340) := by
  have mod : k%695=0 := Nat.dvd_iff_mod_eq_zero.mp dvd
  exact ⟨by omega,by omega,Nat.dvd_iff_mod_eq_zero.mpr (by omega),by omega⟩

theorem available (n k C : ℕ) (large : 16680 ≤ k) (c : 12800 ≤ C) :
    n/(C*(k-8340)) ≤ n/(6400*k) := by
  apply Nat.div_le_div_left _ (by omega)
  have bound := Nat.mul_le_mul_right (k-8340) c
  have halves : k ≤ 2*(k-8340) := by omega
  nlinarith only [bound,halves]

theorem trim {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {N M k l : ℕ} (count : M ≤ N) (length : l+8340=k)
    (Q : Fin N → Fin (k+1) → V)
    (inj : ∀ a i b j, Q a i=Q b j → a=b ∧ i=j)
    (adj : ∀ a (j : Fin k), G.Adj (Q a j.castSucc) (Q a j.succ))
    (bare : ∀ a (j : Fin (k+1)), 0 < j.val → j.val < k → G.degree (Q a j)=2) :
    ∃ P : Fin M → Fin (l+1) → V,
      (∀ a i b j, P a i=P b j → a=b ∧ i=j) ∧
      (∀ a (j : Fin (l)), G.Adj (P a j.castSucc) (P a j.succ)) ∧
      (∀ a j, G.degree (P a j)=2) := by
  let e := Fin.castLEEmb count
  let idx (j : Fin (l+1)) : Fin (k+1) := ⟨4170+j.val,by omega⟩
  let P (a : Fin M) (j : Fin (l+1)) := Q (e a) (idx j)
  refine ⟨P,?_,?_,?_⟩
  · intro a i b j eq
    obtain ⟨ab,ij⟩ := inj _ _ _ _ eq
    refine ⟨e.injective ab,Fin.ext ?_⟩
    have values := congrArg Fin.val ij
    dsimp [idx] at values
    omega
  · intro a j
    let j' : Fin k := ⟨4170+j.val,by omega⟩
    have left : idx j.castSucc=j'.castSucc := Fin.ext rfl
    have right : idx j.succ=j'.succ := by apply Fin.ext; dsimp [idx,j']; omega
    change G.Adj (Q (e a) (idx j.castSucc)) (Q (e a) (idx j.succ))
    rw [left,right]
    exact adj (e a) j'
  · intro a j
    apply bare (e a) (idx j) <;> dsimp [idx] <;> omega

theorem length_growth (M : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, Nat.sqrt (scale n) < k+16680 → M < k := by
  filter_upwards [scale_tendsto.eventually_ge_atTop ((M+16680)^2)] with n h
  have low := Nat.le_sqrt'.mpr h
  intro k close
  omega

theorem sparse (C : ℕ) (C0 : 0 < C) (ε : ℝ) (ε0 : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, Nat.sqrt (scale n) < k+16680 → ((n/(C*k):ℕ):ℝ)/n < ε := by
  filter_upwards [length_growth ⌈1/ε⌉₊,eventually_ge_atTop 1] with n large n1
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

end KotzigInteriorBarePaths
