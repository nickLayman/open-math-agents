import OMAStatements.S_oeis_a400171
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Prime exponents and quotient restrictions for OEIS A400171
The local congruence for the arithmetic derivative gives an exact exponent budget.
The primorial logarithm modulo a prime depends only on digits through that prime.
Together these prove the conjecture on every eligible multiple of 6 or 9 and rule
out quotient one whenever the smallest prime factor is repeated.
-/

namespace A400171
open OMA.S_oeis_a400171

/-- Modulo any prime power dividing k, only the summand indexed by its prime survives. -/
theorem derivative_pow_residue {p k a : ℕ} (hp : p.Prime) (hpk : p ∣ k)
    (hpow : p^a ∣ k) (hk : k ≠ 0) :
    arithmeticDerivative k ≡ k.factorization p * (k/p) [MOD p^a] := by
  have mem := Nat.mem_primeFactors.mpr ⟨hp, hpk, hk⟩
  unfold arithmeticDerivative
  rw [← Finset.sum_erase_add _ _ mem]
  have rem : p^a ∣ ∑ q ∈ k.primeFactors.erase p, k.factorization q * (k/q) := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hc := hp.coprime_iff_not_dvd.mpr
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hpr).mp h).symm)
    have hdiv : p^a ∣ q * (k/q) := by rwa [Nat.mul_div_cancel' hd]
    exact dvd_mul_of_dvd_right ((hc.pow_left a).dvd_of_dvd_mul_left hdiv) _
  simpa using (Nat.modEq_zero_iff_dvd.mpr rem).add_right (k.factorization p * (k/p))

theorem derivative_residue {p k : ℕ} (hp : p.Prime) (hpk : p ∣ k) (hk : k ≠ 0) :
    arithmeticDerivative k ≡ k.factorization p * (k/p) [MOD p] := by
  simpa using derivative_pow_residue (a:=1) hp hpk (by simpa using hpk) hk

/-- At p with exponent e positive and prime to p, the derivative has exponent e-1. -/
theorem exponent_derivative {k p : ℕ} (hk : k ≠ 0) (hp : p.Prime) (hd : p ∣ k)
    (hc : ¬p ∣ k.factorization p) :
    (arithmeticDerivative k).factorization p + 1 = k.factorization p := by
  let e := k.factorization p
  have he : 0 < e := hp.factorization_pos_of_dvd hk hd
  have hpos : 0 < k/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have hterm : e * (k/p) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos he hpos)
  have ht : (e * (k/p)).factorization p = e-1 := by
    rw [Nat.factorization_mul he.ne' hpos.ne', Finsupp.add_apply, Nat.factorization_div hd,
      Finsupp.tsub_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hc, zero_add]
  have res := derivative_pow_residue (a:=e) hp hd ((hp.pow_dvd_iff_le_factorization hk).mpr le_rfl) hk
  have high : ¬p^e ∣ arithmeticDerivative k := by
    intro h
    have H := (hp.pow_dvd_iff_le_factorization hterm).mp ((res.dvd_iff (dvd_refl _)).mp h)
    rw [ht] at H
    omega
  have d0 : arithmeticDerivative k ≠ 0 := fun h => high (h ▸ dvd_zero _)
  have lo : p^(e-1) ∣ arithmeticDerivative k :=
    (res.dvd_iff (Nat.pow_dvd_pow p (Nat.sub_le e 1))).mpr
      ((hp.pow_dvd_iff_le_factorization hterm).mpr ht.ge)
  have h1 := (hp.pow_dvd_iff_le_factorization d0).mp lo
  have h2 := mt (hp.pow_dvd_iff_le_factorization d0).mpr high
  change _ + 1 = e
  omega

theorem square_dvd_derivative {p k : ℕ} (hp : p.Prime) (hs : p^2 ∣ k) (hk : k ≠ 0) :
    p ∣ arithmeticDerivative k := by
  have d : p ∣ k := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
  have e : p ∣ k/p := (Nat.dvd_div_iff_mul_dvd d).mpr (by simpa [pow_two] using hs)
  exact ((derivative_residue hp d hk).dvd_iff (dvd_refl p)).mpr (dvd_mul_of_dvd_right e _)

theorem single_not_dvd_derivative {p k : ℕ} (hp : p.Prime) (d : p ∣ k) (hs : ¬p^2 ∣ k)
    (hk : k ≠ 0) : ¬p ∣ arithmeticDerivative k := by
  have h1 := hp.factorization_pos_of_dvd hk d
  have h2 := mt (hp.pow_dvd_iff_le_factorization hk).mpr hs
  have exp : k.factorization p = 1 := by omega
  have he : ¬p ∣ k/p := fun h => hs (by simpa [pow_two] using (Nat.dvd_div_iff_mul_dvd d).mp h)
  intro hd
  exact he (by simpa [exp] using ((derivative_residue hp d hk).dvd_iff (dvd_refl p)).mp hd)

/-- The exponents in L(k) and in the quotient must add to precisely e-1. -/
theorem exponent_budget {k p : ℕ} (hk : k ≠ 0) (hp : p.Prime) (d : p ∣ k)
    (small : ¬p^p ∣ k) (hd : primorialLog k ∣ arithmeticDerivative k) :
    (primorialLog k).factorization p + (arithmeticDerivative k / primorialLog k).factorization p
      + 1 = k.factorization p := by
  have pos := hp.factorization_pos_of_dvd hk d
  have lt : k.factorization p < p := lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization hk).mpr small)
  have budget := exponent_derivative hk hp d (fun h => lt.not_ge (Nat.le_of_dvd pos h))
  have dpos : 0 < arithmeticDerivative k := by
    exact lt_of_lt_of_le (Nat.mul_pos pos (Nat.div_pos (Nat.le_of_dvd (by omega) d) hp.pos))
      (Finset.single_le_sum (f := fun x => k.factorization x * (k/x)) (fun _ _ => Nat.zero_le _)
        (Nat.mem_primeFactors.mpr ⟨hp,d,hk⟩))
  have mul := Nat.mul_div_cancel' hd
  have nz : primorialLog k * (arithmeticDerivative k / primorialLog k) ≠ 0 := fun h => dpos.ne' (mul.symm.trans h)
  change _ * _ = arithmeticDerivative k at mul
  rw [← mul] at budget
  simpa only [Nat.factorization_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
    Finsupp.add_apply] using budget

/-- Terms above p vanish modulo p, so the log residue depends only on the early digits. -/
theorem log_prefix_residue (k : ℕ) {p : ℕ} (hp : p.Prime) :
    primorialLog k ≡ ∑ q ∈ k.primeFactors with q ≤ p, k.factorization q * primorial (q-1)
      [MOD p] := by
  unfold primorialLog
  rw [← Finset.sum_filter_add_sum_filter_not k.primeFactors (· ≤ p)]
  have rem : p ∣ ∑ q ∈ k.primeFactors with ¬q ≤ p, k.factorization q * primorial (q-1) := by
    apply Finset.dvd_sum
    intro q hq
    have h := (Finset.mem_filter.mp hq).2
    exact dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr (by omega)) _
  simpa using (Nat.modEq_zero_iff_dvd.mpr rem).add_left
    (∑ q ∈ k.primeFactors with q ≤ p, k.factorization q * primorial (q-1))

/-- Equality requires a vanishing prefix modulo p exactly at repeated primes of k. -/
theorem equality_prefix {k p : ℕ} (hk : k ≠ 0) (hp : p.Prime) (hpk : p ∣ k)
    (heq : arithmeticDerivative k = primorialLog k) :
    (p ∣ ∑ q ∈ k.primeFactors with q ≤ p, k.factorization q * primorial (q-1)) ↔ p^2 ∣ k := by
  rw [← (log_prefix_residue k hp).dvd_iff (dvd_refl p), ← heq]
  exact ⟨fun h => by_contra fun hn => single_not_dvd_derivative hp hpk hn hk h,
    fun h => square_dvd_derivative hp h hk⟩

/-- For the smallest factor p, its own log digit is the entire prefix. -/
theorem minFac_not_dvd_log {k : ℕ} (hk : 1 < k) (small : ¬k.minFac^k.minFac ∣ k) :
    ¬k.minFac ∣ primorialLog k := by
  have hp := Nat.minFac_prime (by omega : k ≠ 1)
  have hd := Nat.minFac_dvd k
  have hn : k ≠ 0 := by omega
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
  have only : k.primeFactors.filter (· ≤ k.minFac) = {k.minFac} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨h,hle⟩
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
      exact le_antisymm hle (Nat.minFac_le_of_dvd pr.two_le dv)
    · rintro rfl
      exact ⟨hmem, le_rfl⟩
  have res := (log_prefix_residue k hp).dvd_iff (dvd_refl k.minFac)
  rw [only, Finset.sum_singleton] at res
  intro h
  rcases hp.dvd_mul.mp (res.mp h) with h|h
  · exact small ((hp.pow_dvd_iff_le_factorization hn).mpr
      (Nat.le_of_dvd (hp.factorization_pos_of_dvd hn hd) h))
  · have := hp.dvd_primorial_iff.mp h
    have := hp.pos
    omega

theorem repeated_minFac_dvd_quotient {k : ℕ} (hk : 1 < k) (small : ¬k.minFac^k.minFac ∣ k)
    (hs : k.minFac^2 ∣ k) (hd : primorialLog k ∣ arithmeticDerivative k) :
    k.minFac ∣ arithmeticDerivative k / primorialLog k := by
  have hp := Nat.minFac_prime (by omega : k ≠ 1)
  have h := square_dvd_derivative hp hs (by omega)
  rw [← Nat.mul_div_cancel' hd] at h
  exact (hp.dvd_mul.mp h).resolve_left (minFac_not_dvd_log hk small)

private theorem log_mod_three_list (l : List ℕ) (hp : ∀ x ∈ l, x.Prime) :
    (l.map (fun p => primorial (p-1))).sum ≡ l.count 2 + 2*l.count 3 [MOD 3] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have tail := ih (fun p h => hp p (by simp [h]))
    have ha := hp a (by simp)
    by_cases eq2 : a = 2
    · subst a
      simpa [List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        show primorial 1 = 1 by decide] using tail.add_left 1
    by_cases eq3 : a = 3
    · subst a
      simpa [List.count_cons, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        show primorial 2 = 2 by decide] using tail.add_left 2
    have hdiv : 3 ∣ primorial (a-1) :=
      Nat.prime_three.dvd_primorial_iff.mpr (by have := ha.two_le; omega)
    have h := (Nat.modEq_zero_iff_dvd.mpr hdiv).add tail
    simpa [List.count_cons, beq_iff_eq, eq2, eq3, Ne.symm eq2, Ne.symm eq3] using h

theorem log_mod_three (k : ℕ) :
    primorialLog k ≡ k.factorization 2 + 2*k.factorization 3 [MOD 3] := by
  have h := log_mod_three_list k.primeFactorsList (fun _ hm => Nat.prime_of_mem_primeFactorsList hm)
  rw [Finset.sum_list_map_count] at h
  simpa [primorialLog, Nat.primeFactorsList_count_eq] using h

theorem nine_dvd_forces_three_dvd_quotient {k : ℕ} (hk : k ≠ 0)
    (four : ¬4 ∣ k) (twentySeven : ¬27 ∣ k) (nine : 9 ∣ k)
    (hd : primorialLog k ∣ arithmeticDerivative k) :
    3 ∣ arithmeticDerivative k / primorialLog k := by
  have h2 := mt (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hk).mpr four
  have lo := (Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) hk).mp nine
  have hi := mt (Nat.prime_three.pow_dvd_iff_le_factorization (k:=3) hk).mpr twentySeven
  have residue := log_mod_three k
  change primorialLog k % 3 = _ at residue
  have hlog : ¬3 ∣ primorialLog k := by omega
  have hd3 := square_dvd_derivative Nat.prime_three (show 3^2 ∣ k from nine) hk
  have hp : 3 ∣ primorialLog k * (arithmeticDerivative k / primorialLog k) := by
    rwa [Nat.mul_div_cancel' hd]
  exact (Nat.prime_three.dvd_mul.mp hp).resolve_left hlog

/-- A term divisible by both 2 and 3 must contain 3 at least twice. -/
theorem six_forces_nine {k : ℕ} (hk : k ≠ 0) (four : ¬4 ∣ k) (six : 6 ∣ k)
    (hd : primorialLog k ∣ arithmeticDerivative k) : 9 ∣ k := by
  by_contra h9
  have h2 : 2 ∣ k := (by decide : 2 ∣ 6).trans six
  have h3 : 3 ∣ k := (by decide : 3 ∣ 6).trans six
  have e2lo := Nat.prime_two.factorization_pos_of_dvd hk h2
  have e3lo := Nat.prime_three.factorization_pos_of_dvd hk h3
  have e2hi := mt (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hk).mpr four
  have e3hi := mt (Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) hk).mpr h9
  have residue := log_mod_three k
  change primorialLog k % 3 = _ at residue
  have log3 : 3 ∣ primorialLog k := by omega
  exact single_not_dvd_derivative Nat.prime_three h3 h9 hk (log3.trans hd)

/-- The conjecture holds on all terms divisible by 6 or 9. -/
theorem main_six_or_nine {k : ℕ} (hk : 1 < k) (region : 6 ∣ k ∨ 9 ∣ k)
    (hpow : ∀ p : ℕ, p.Prime → ¬p^p ∣ k) (hd : primorialLog k ∣ arithmeticDerivative k) :
    arithmeticDerivative k / primorialLog k = 1 ↔ Squarefree k := by
  have h0 : k ≠ 0 := by omega
  have h9 := region.elim (fun h => six_forces_nine h0 (hpow 2 Nat.prime_two) h hd) id
  have d := nine_dvd_forces_three_dvd_quotient h0 (hpow 2 Nat.prime_two)
    (hpow 3 Nat.prime_three) h9 hd
  constructor
  · intro h
    rw [h] at d
    exact False.elim (Nat.prime_three.not_dvd_one d)
  · intro sf
    exact False.elim (Nat.squarefree_iff_prime_squarefree.mp sf 3 Nat.prime_three h9)

end A400171
