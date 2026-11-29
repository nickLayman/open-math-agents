import OMAStatements.S_oeis_a328982
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.PiLex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum

/- Definitions and supporting proofs by the contributors to Left to Solve PRs
75704 and 75744 (cole-dexter). The latter proves S_min and the four
first-difference formulas used below. See the original PR for attribution:
https://github.com/lefttosolve2/open-math-agents/pull/75744 -/
namespace A328982Aux

/-- Positive, distinct terms; distinct first differences; no term is a first difference. -/
def Admissible (f : ℕ → ℤ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → f m = f n → m = n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → f (m + 1) - f m = f (n + 1) - f n → m = n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → f m ≠ f (n + 1) - f n)

/-- `g` is lexicographically smaller than `f` (indices from 1). -/
def LexLt (g f : ℕ → ℤ) : Prop :=
  ∃ n, 1 ≤ n ∧ (∀ k, 1 ≤ k → k < n → g k = f k) ∧ g n < f n

/-- The correction term: 1 if the binary expansion of t ends in an odd number of zeros. -/
def oddZeros (t : ℕ) : ℤ := if Odd (padicValNat 2 t) then 1 else 0

end A328982Aux
namespace A328982Aux.Formulas
open A328982Aux

theorem cc_bd (t : ℕ) : 0 ≤ oddZeros t ∧ oddZeros t ≤ 1 := by
  unfold oddZeros; split_ifs <;> norm_num

theorem cc_zero : oddZeros 0 = 0 := by simp [oddZeros]

theorem cc_odd (w : ℕ) : oddZeros (2 * w + 1) = 0 := by
  unfold oddZeros
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

theorem cc_even (w : ℕ) (hw : 1 ≤ w) : oddZeros (2 * w) = 1 - oddZeros w := by
  have h : padicValNat 2 (2 * w) = padicValNat 2 w + 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]; ring
  unfold oddZeros; rw [h]
  by_cases ho : Odd (padicValNat 2 w)
  · have : ¬ Odd (padicValNat 2 w + 1) := by rw [Nat.odd_add_one]; simpa using ho
    simp [ho, this]
  · have : Odd (padicValNat 2 w + 1) := by rw [Nat.odd_add_one]; exact ho
    simp [ho, this]

def S (n : ℕ) : ℤ :=
  if n % 4 = 0 then 5 * ((n / 4 : ℕ) : ℤ)
  else if n % 4 = 1 then 10 * ((n / 4 : ℕ) : ℤ) + 1 + oddZeros (n / 4)
  else if n % 4 = 2 then 5 * ((n / 4 : ℕ) : ℤ) + 3
  else 10 * ((n / 4 : ℕ) : ℤ) + 7

theorem S0 (u : ℕ) : S (4 * u) = 5 * (u : ℤ) := by
  unfold S
  rw [if_pos (by omega), show 4 * u / 4 = u by omega]

theorem S1 (u : ℕ) : S (4 * u + 1) = 10 * (u : ℤ) + 1 + oddZeros u := by
  unfold S
  rw [if_neg (by omega), if_pos (by omega), show (4 * u + 1) / 4 = u by omega]

theorem S2 (u : ℕ) : S (4 * u + 2) = 5 * (u : ℤ) + 3 := by
  unfold S
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (4 * u + 2) / 4 = u by omega]

theorem S3 (u : ℕ) : S (4 * u + 3) = 10 * (u : ℤ) + 7 := by
  unfold S
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (4 * u + 3) / 4 = u by omega]

theorem S4 (u : ℕ) : S (4 * u + 4) = 5 * (u : ℤ) + 5 := by
  rw [show 4 * u + 4 = 4 * (u + 1) by ring, S0]; push_cast; ring

def T (n : ℕ) : ℤ := S (n + 1) - S n

theorem T0 (u : ℕ) : T (4 * u) = 5 * (u : ℤ) + 1 + oddZeros u := by
  unfold T; rw [S1, S0]; ring

theorem T1 (u : ℕ) : T (4 * u + 1) = -(5 * (u : ℤ) - 2 + oddZeros u) := by
  unfold T; rw [show 4 * u + 1 + 1 = 4 * u + 2 by ring, S2, S1]; ring

theorem T2 (u : ℕ) : T (4 * u + 2) = 5 * (u : ℤ) + 4 := by
  unfold T; rw [show 4 * u + 2 + 1 = 4 * u + 3 by ring, S3, S2]; ring

theorem T3 (u : ℕ) : T (4 * u + 3) = -(5 * (u : ℤ) + 2) := by
  unfold T; rw [show 4 * u + 3 + 1 = 4 * u + 4 by ring, S4, S3]; ring

theorem rep (n : ℕ) : ∃ u, n = 4 * u ∨ n = 4 * u + 1 ∨ n = 4 * u + 2 ∨ n = 4 * u + 3 :=
  ⟨n / 4, by omega⟩

/-- the parity package for the correction term -/
theorem par (u : ℕ) : ∃ w, (u = 2 * w + 1 ∧ oddZeros u = 0) ∨
    (u = 2 * w ∧ (w = 0 ∨ oddZeros u = 1 - oddZeros w)) := by
  rcases Nat.even_or_odd' u with ⟨w, rfl | rfl⟩
  · refine ⟨w, Or.inr ⟨rfl, ?_⟩⟩
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inl h
    · exact Or.inr (cc_even w h)
  · exact ⟨w, Or.inl ⟨rfl, cc_odd w⟩⟩

theorem S_pos (n : ℕ) (hn : 1 ≤ n) : 0 < S n := by
  obtain ⟨u, h | h | h | h⟩ := rep n <;> subst h
  · rw [S0]; omega
  · rw [S1]; have := cc_bd u; omega
  · rw [S2]; omega
  · rw [S3]; omega

theorem S_inj (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (h : S m = S n) : m = n := by
  obtain ⟨u, h1 | h1 | h1 | h1⟩ := rep m <;> obtain ⟨v, h2 | h2 | h2 | h2⟩ := rep n <;>
    subst h1 <;> subst h2 <;>
    simp only [S0, S1, S2, S3] at h <;>
    have := cc_bd u <;> have := cc_bd v <;> omega

theorem T_inj (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (h : T m = T n) : m = n := by
  have c0 := cc_zero
  obtain ⟨u, h1 | h1 | h1 | h1⟩ := rep m <;> obtain ⟨v, h2 | h2 | h2 | h2⟩ := rep n <;>
    subst h1 <;> subst h2 <;>
    simp only [T0, T1, T2, T3] at h <;>
    have := cc_bd u <;> have := cc_bd v <;>
    rcases Nat.eq_zero_or_pos u with hu | hu <;> rcases Nat.eq_zero_or_pos v with hv | hv <;>
    (try subst hu) <;> (try subst hv) <;> simp only [cc_zero] at * <;> omega

theorem cz (u : ℕ) : u ≠ 0 ∨ oddZeros u = 0 := by
  rcases Nat.eq_zero_or_pos u with h | h
  · subst h; exact Or.inr cc_zero
  · exact Or.inl (by omega)

theorem key1 (u v : ℕ) : v = 0 ∨ 10 * (u : ℤ) + 1 + oddZeros u ≠ 5 * (v : ℤ) + 1 + oddZeros v := by
  obtain ⟨w, ⟨hw, hcw⟩ | ⟨hw, hcw⟩⟩ := par v
  · right; subst hw; have := cc_bd u; push_cast; rw [hcw]; omega
  · rcases hcw with hcw | hcw
    · left; omega
    · right; subst hw; push_cast; rw [hcw]
      have := cc_bd u; have := cc_bd w
      by_cases huw : u = w
      · subst huw; omega
      · omega

theorem key2 (u v : ℕ) : 10 * (u : ℤ) + 7 ≠ 5 * (v : ℤ) + 1 + oddZeros v := by
  obtain ⟨w, ⟨hw, hcw⟩ | ⟨hw, hcw⟩⟩ := par v
  · subst hw; push_cast; rw [hcw]; omega
  · subst hw; have := cc_bd (2 * w); push_cast; omega

theorem S_ne_T (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : S m ≠ T n := by
  intro h
  obtain ⟨u, h1 | h1 | h1 | h1⟩ := rep m <;> obtain ⟨v, h2 | h2 | h2 | h2⟩ := rep n <;>
    subst h1 <;> subst h2 <;>
    simp only [S0, S1, S2, S3, T0, T1, T2, T3] at h <;>
    have := cc_bd u <;> have := cc_bd v <;> have := cz u <;> have := cz v <;>
    have := key1 u v <;> have := key2 u v <;> omega

theorem S_adm : Admissible S := by
  refine ⟨S_pos, S_inj, ?_, ?_⟩
  · intro m n hm hn h; exact T_inj m n hm hn h
  · intro m n hm hn h; exact S_ne_T m n hm hn h

theorem helper12 (q : ℕ) (hq : 1 ≤ q) (y : ℤ) (hy : y = 5 * q + 1 ∨ y = 5 * q + 2) :
    T (4 * q) = y ∨ (∃ w, 1 ≤ w ∧ q = 2 * w ∧ S (4 * w + 1) = y) ∨
      (∃ w, q = 2 * w + 1 ∧ S (4 * w + 3) = y) := by
  rw [T0]
  have := cc_bd q
  by_cases h : 5 * (q : ℤ) + 1 + oddZeros q = y
  · exact Or.inl h
  · right
    obtain ⟨w, ⟨hw, hcw⟩ | ⟨hw, hcw⟩⟩ := par q
    · right; refine ⟨w, hw, ?_⟩; rw [S3]; subst hw; push_cast at *; omega
    · left
      rcases hcw with hcw | hcw
      · omega
      · refine ⟨w, by omega, hw, ?_⟩; rw [S1]; have := cc_bd w; subst hw; push_cast at *; omega

theorem cover (y : ℤ) (hy : 1 ≤ y) :
    (∃ k, 1 ≤ k ∧ S k = y ∧ (5 * (k : ℤ) ≤ 4 * y ∨ k = 1)) ∨
      (∃ k, 1 ≤ k ∧ T k = y ∧ 5 * (k : ℤ) + 3 ≤ 4 * y) := by
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ y)
  have hy' : 1 ≤ y := by exact_mod_cast hy
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ y = 5 * q + r := ⟨y / 5, y % 5, by omega, by omega⟩
  have hc0 := cc_zero
  interval_cases r
  · left; refine ⟨4 * q, by omega, ?_, ?_⟩
    · rw [S0]; push_cast; ring
    · left; push_cast; omega
  · rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; left; refine ⟨1, le_refl _, ?_, Or.inr rfl⟩
      have := S1 0; simp only [hc0] at this; simpa using this
    · rcases helper12 q hq (5 * q + 1) (Or.inl rfl) with h | ⟨w, hw1, hw, h⟩ | ⟨w, hw, h⟩
      · right; refine ⟨4 * q, by omega, by rw [h]; push_cast; ring, ?_⟩; push_cast; omega
      · left; refine ⟨4 * w + 1, by omega, by rw [h]; push_cast; ring, ?_⟩; left; push_cast; omega
      · left; refine ⟨4 * w + 3, by omega, by rw [h]; push_cast; ring, ?_⟩; left; push_cast; omega
  · rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; right; refine ⟨1, le_refl _, ?_, by norm_num⟩
      have := T1 0; simp only [hc0] at this; simpa using this
    · rcases helper12 q hq (5 * q + 2) (Or.inr rfl) with h | ⟨w, hw1, hw, h⟩ | ⟨w, hw, h⟩
      · right; refine ⟨4 * q, by omega, by rw [h]; push_cast; ring, ?_⟩; push_cast; omega
      · left; refine ⟨4 * w + 1, by omega, by rw [h]; push_cast; ring, ?_⟩; left; push_cast; omega
      · left; refine ⟨4 * w + 3, by omega, by rw [h]; push_cast; ring, ?_⟩; left; push_cast; omega
  · left; refine ⟨4 * q + 2, by omega, ?_, ?_⟩
    · rw [S2]; push_cast; ring
    · left; push_cast; omega
  · right; refine ⟨4 * q + 2, by omega, ?_, ?_⟩
    · rw [T2]; push_cast; ring
    · push_cast; omega

/-- conflict of a value y with the prefix of length m -/
def Conf (m : ℕ) (y : ℤ) : Prop :=
  (∃ k, 1 ≤ k ∧ k ≤ m ∧ S k = y) ∨ (∃ k, 1 ≤ k ∧ k + 1 ≤ m ∧ T k = y)

theorem cover' (m : ℕ) (hm : 1 ≤ m) (y : ℤ) (hy : 1 ≤ y) (hb : 4 * y ≤ 5 * (m : ℤ) - 2) :
    Conf m y := by
  rcases cover y hy with ⟨k, hk, h, hb'⟩ | ⟨k, hk, h, hb'⟩
  · left; refine ⟨k, hk, ?_, h⟩; omega
  · right; refine ⟨k, hk, ?_, h⟩; omega

theorem confS (m : ℕ) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) : Conf m (S k) :=
  Or.inl ⟨k, hk, hkm, rfl⟩

theorem confT (m : ℕ) (k : ℕ) (hk : 1 ≤ k) (hkm : k + 1 ≤ m) : Conf m (T k) :=
  Or.inr ⟨k, hk, hkm, rfl⟩

theorem minimal (m : ℕ) (hm : 1 ≤ m) (x : ℤ) (hx1 : 1 ≤ x) (hx : x < S (m + 1)) :
    Conf m x ∨ Conf m (x - S m) := by
  by_cases h1 : 4 * x ≤ 5 * (m : ℤ) - 2
  · exact Or.inl (cover' m hm x hx1 h1)
  by_cases h3 : x = S m
  · left; rw [h3]; exact confS m m hm le_rfl
  by_cases h2 : S m < x ∧ 4 * (x - S m) ≤ 5 * (m : ℤ) - 2
  · exact Or.inr (cover' m hm _ (by omega) h2.2)
  obtain ⟨u, hu | hu | hu | hu⟩ := rep m <;> subst hu
  · -- m = 4u, u >= 1
    rw [show 4 * u + 1 = 4 * u + 1 from rfl, S1] at hx
    rw [S0] at h3 h2
    have := cc_bd u
    right
    by_cases hy : x - 5 * u = 5 * u
    · rw [S0, hy, ← S0]; exact confS _ _ hm le_rfl
    · rw [S0]
      have hcu : oddZeros u = 1 := by push_cast at *; omega
      have hx' : x - 5 * u = 5 * u + 1 := by push_cast at *; omega
      rcases helper12 u (by omega) (x - 5 * u) (Or.inl hx') with h | ⟨w, hw1, hw, h⟩ | ⟨w, hw, h⟩
      · rw [T0, hcu] at h; omega
      · rw [← h]; exact confS _ _ (by omega) (by omega)
      · rw [← h]; exact confS _ _ (by omega) (by omega)
  · -- m = 4u+1
    rw [show 4 * u + 1 + 1 = 4 * u + 2 by ring, S2] at hx
    have hxv : x = 5 * u + 1 ∨ x = 5 * u + 2 := by push_cast at *; omega
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · subst hu0
      rcases hxv with hxv | hxv
      · left; have := S1 0; simp only [cc_zero] at this
        rw [hxv]; simp only [Nat.cast_zero, mul_zero, zero_add]
        rw [show (1 : ℤ) = S 1 from (by simpa using this : S 1 = 1).symm]; exact confS _ _ le_rfl le_rfl
      · right; have := S1 0; simp only [cc_zero] at this
        have h1' : S 1 = 1 := by simpa using this
        rw [show 4 * 0 + 1 = 1 by rfl, h1', hxv]; simp only [Nat.cast_zero, mul_zero, zero_add]
        rw [show (2 : ℤ) - 1 = S 1 by rw [h1']; norm_num]; exact confS _ _ le_rfl le_rfl
    · left
      rcases helper12 u hu0 x hxv with h | ⟨w, hw1, hw, h⟩ | ⟨w, hw, h⟩
      · rw [← h]; exact confT _ _ (by omega) (by omega)
      · rw [← h]; exact confS _ _ (by omega) (by omega)
      · rw [← h]; exact confS _ _ (by omega) (by omega)
  · -- m = 4u+2
    rw [show 4 * u + 2 + 1 = 4 * u + 3 by ring, S3] at hx
    rw [S2] at h3 h2
    right
    have hy : x - (5 * u + 3) = 5 * u + 3 := by push_cast at *; omega
    rw [S2, hy, ← S2]; exact confS _ _ (by omega) le_rfl
  · -- m = 4u+3
    rw [show 4 * u + 3 + 1 = 4 * u + 4 by ring, S4] at hx
    left
    have hxv : x = 5 * u + 4 := by push_cast at *; omega
    rw [hxv, ← T2]; exact confT _ _ (by omega) (by omega)

theorem S_min (g : ℕ → ℤ) (hg : Admissible g) : ¬ LexLt g S := by
  rintro ⟨n, hn, hag, hlt⟩
  obtain ⟨hpos, hinj, hdinj, hdis⟩ := hg
  have hgn := hpos n hn
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    have := S1 0; simp only [cc_zero] at this
    have h1 : S 1 = 1 := by simpa using this
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hgm : g m = S m := hag m hm (by omega)
  rcases minimal m hm (g (m + 1)) hgn hlt with (⟨k, hk, hkm, h⟩ | ⟨k, hk, hkm, h⟩) |
      (⟨k, hk, hkm, h⟩ | ⟨k, hk, hkm, h⟩)
  · rw [← hag k hk (by omega)] at h; have := hinj k (m + 1) hk (by omega) h; omega
  · unfold T at h; rw [← hag k hk (by omega), ← hag (k + 1) (by omega) (by omega)] at h
    exact hdis (m + 1) k (by omega) hk h.symm
  · rw [← hag k hk (by omega), ← hgm] at h
    exact hdis k m hk hm h
  · unfold T at h; rw [← hag k hk (by omega), ← hag (k + 1) (by omega) (by omega), ← hgm] at h
    have := hdinj m k hm hk h.symm; omega

end A328982Aux.Formulas

namespace A328982Aux.Bridge
open A328982Aux A328982Aux.Formulas OMA.S_oeis_a328982

private def seq (i : ℕ) : ℕ := (S (i+1)).toNat

private theorem cast_seq (i : ℕ) : (seq i : ℤ) = S (i+1) :=
  Int.toNat_of_nonneg (S_pos _ (by omega)).le

private theorem diff_seq (i : ℕ) : difference seq i = T (i+1) := by
  simp only [difference, cast_seq, T]

private theorem seq_admissible : admissible seq := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · have := cast_seq i; have := S_pos (i+1) (by omega); omega
  · have hh := congrArg (fun x : ℕ => (x : ℤ)) h
    simp only [cast_seq] at hh
    have := S_inj _ _ (by omega) (by omega) hh
    omega
  · rw [diff_seq, diff_seq] at h
    have := T_inj _ _ (by omega) (by omega) h
    omega
  · rw [cast_seq, diff_seq] at h
    exact S_ne_T _ _ (by omega) (by omega) h

private theorem seq_least (t : ℕ → ℕ) (h : admissible t) :
    t = seq ∨ Pi.Lex (· < ·) (· < ·) seq t := by
  classical
  by_cases heq : t = seq
  · exact Or.inl heq
  right
  have hn : ∃ i, t i ≠ seq i := Function.ne_iff.mp heq
  let i := Nat.find hn
  have ne : t i ≠ seq i := Nat.find_spec hn
  have prev (j : ℕ) (hj : j < i) : t j = seq j := by
    by_contra ht
    exact (Nat.find_min hn hj) ht
  refine ⟨i, fun j hj => (prev j hj).symm, ?_⟩
  by_contra! hle
  have hlt : t i < seq i := by omega
  let g (n : ℕ) : ℤ := t (n-1)
  have gd (n : ℕ) (hn : 1 ≤ n) : g (n+1) - g n = difference t (n-1) := by
    dsimp [g, difference]
    rw [Nat.sub_add_cancel hn]
  have hg : Admissible g := by
    refine ⟨fun n _ => ?_, fun m n hm hn he => ?_, fun m n hm hn he => ?_,
      fun m n _ hn he => ?_⟩
    · dsimp [g]; exact_mod_cast h.1 (n-1)
    · dsimp [g] at he
      have hh := h.2.1 (show t (m-1) = t (n-1) by exact_mod_cast he)
      omega
    · rw [gd _ hm, gd _ hn] at he
      have hh := h.2.2.1 he
      omega
    · exact h.2.2.2 (m-1) (n-1) ((gd _ hn) ▸ he)
  apply S_min g hg
  refine ⟨i+1, by omega, fun k hk hki => ?_, ?_⟩
  · have pk := prev (k-1) (by omega)
    dsimp [g]; rw [pk, cast_seq, Nat.sub_add_cancel hk]
  · dsimp [g]; rw [← cast_seq]
    exact_mod_cast hlt

private theorem correction (t : ℕ) :
    oddZeros t = ((t.factorization 2 % 2 : ℕ) : ℤ) := by
  rw [Nat.factorization_def _ Nat.prime_two]
  unfold oddZeros
  split_ifs with h
  · rw [Nat.odd_iff.mp h]; decide
  · have h' : padicValNat 2 t % 2 ≠ 1 := fun a => h (Nat.odd_iff.mpr a)
    omega

theorem negative_range (k : ℕ) : occursInA328982 k ↔ ∃ i, difference seq i = -(k : ℤ) := by
  constructor
  · rintro (⟨m,rfl⟩ | ⟨m,hm,rfl⟩)
    · refine ⟨4*m+2, ?_⟩
      rw [diff_seq, show 4*m+2+1=4*m+3 by omega, T3]; push_cast; ring
    · refine ⟨4*m, ?_⟩
      rw [diff_seq,T1,correction]; omega
  · rintro ⟨i,hi⟩
    rw [diff_seq] at hi
    obtain ⟨m,h | h | h | h⟩ := rep (i+1)
    · rw [h,T0] at hi; have := cc_bd m; omega
    · rw [h,T1,correction] at hi
      by_cases hm : m=0
      · subst m; simp at hi; omega
      · exact Or.inr ⟨m,by omega,by omega⟩
    · rw [h,T2] at hi; omega
    · rw [h,T3] at hi
      exact Or.inl ⟨m, by omega⟩

end A328982Aux.Bridge

open A328982Aux.Bridge in
theorem OMA.solution : type_of% @OMA.S_oeis_a328982.main :=
  ⟨seq, seq_admissible, seq_least, negative_range⟩
