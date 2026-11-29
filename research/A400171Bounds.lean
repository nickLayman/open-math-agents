import OMAStatements.S_oeis_a400171
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.NormNum

/-!
# Bounded prime-factor count in OEIS A400171
For each fixed count, Bertrand's postulate turns one primorial estimate into a bound on
the largest prime of any term. At count at most five, a kernel-checked enumeration
gives the complete list. Prime factors are counted with multiplicity.
-/

namespace A400171
open OMA.S_oeis_a400171 Finset

/-- Passing from n to 2n multiplies the primorial by at least n+1. -/
theorem primorial_double (n : ℕ) (hn : n ≠ 0) :
    (n+1)*primorial n ≤ primorial (2*n) := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  have cop := hp.coprime_iff_not_dvd.mpr (fun hd => (Nat.not_le_of_lt hlo) ((hp.dvd_primorial_iff).mp hd))
  have div := cop.mul_dvd_of_dvd_of_dvd (hp.dvd_primorial_iff.mpr hhi)
    (primorial_dvd_primorial (show n ≤ 2*n by omega))
  exact (Nat.mul_le_mul_right _ hlo).trans (Nat.le_of_dvd (primorial_pos _) div)

/-- A single primorial comparison at C certifies all subsequent comparisons. -/
theorem propagate {r d C : ℕ} (hC : 2^d ≤ C) (base : r*(2*C)^d < primorial C)
    (n : ℕ) (hn : C ≤ n) : r*(n+1)^d < primorial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 2*C
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left r (Nat.pow_le_pow_left (by omega) _))
        (lt_of_lt_of_le base (primorial_mono hn))
    · let m := n/2
      have pos : 0 < C := lt_of_lt_of_le (Nat.two_pow_pos _) hC
      have hm : C ≤ m := by dsimp [m]; omega
      have mle : m < n := by dsimp [m]; omega
      have bound := ih m mle hm
      calc
        r * (n+1)^d ≤ r * (2*(m+1))^d := by
          apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; dsimp [m]; omega
        _ = 2^d * (r*(m+1)^d) := by rw [mul_pow]; ac_rfl
        _ < 2^d * primorial m := Nat.mul_lt_mul_of_pos_left bound (Nat.two_pow_pos _)
        _ ≤ (m+1)*primorial m := Nat.mul_le_mul_right _ (by omega)
        _ ≤ primorial (2*m) := primorial_double _ (by omega)
        _ ≤ primorial n := primorial_mono (by dsimp [m]; omega)

theorem derivative_eq_list (k : ℕ) :
    arithmeticDerivative k = (k.primeFactorsList.map (k / ·)).sum := by
  rw [Finset.sum_list_map_count]
  simp [arithmeticDerivative, Nat.primeFactorsList_count_eq]

theorem log_eq_list (k : ℕ) :
    primorialLog k = (k.primeFactorsList.map (fun p => primorial (p-1))).sum := by
  rw [Finset.sum_list_map_count]
  simp [primorialLog, Nat.primeFactorsList_count_eq]

theorem derivative_bound {k q t : ℕ} (hk : k ≠ 0)
    (hl : k.primeFactorsList.length ≤ t+1)
    (hq : ∀ p ∈ k.primeFactorsList, p ≤ q) (qpos : 0 < q) :
    arithmeticDerivative k ≤ (t+1)*q^t := by
  have single (p : ℕ) (hp : p ∈ k.primeFactorsList) : k / p ≤ q^t := by
    let s := k.primeFactorsList.erase p
    have eq : p * s.prod = k := (List.prod_erase hp).trans (Nat.prod_primeFactorsList hk)
    have pp := (Nat.prime_of_mem_primeFactorsList hp).pos
    have lens : s.length ≤ t := by
      have := List.length_erase_of_mem hp
      dsimp [s]; omega
    calc
      k / p = s.prod := by rw [← eq, Nat.mul_div_cancel_left _ pp]
      _ ≤ q ^ s.length := List.prod_le_pow_card _ _ (fun x hx => hq x (List.mem_of_mem_erase hx))
      _ ≤ q ^ t := Nat.pow_le_pow_right qpos lens
  rw [derivative_eq_list]
  have aux (l : List ℕ) (H : ∀ p ∈ l, k / p ≤ q^t) :
      (l.map (k / ·)).sum ≤ l.length * q^t := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have bound := ih (fun p hp => H p (by simp [hp]))
      have head := H a (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  exact (aux _ single).trans (Nat.mul_le_mul_right _ hl)

/-- All prime divisors are at most C under a checkable numerical condition. -/
theorem prime_bound {k C t : ℕ} (hk : 1 < k) (hl : k.primeFactorsList.length ≤ t+1)
    (hd : primorialLog k ∣ arithmeticDerivative k)
    (size : 2^t ≤ C) (base : (t+1)*(2*C)^t < primorial C) :
    ∀ p ∈ k.primeFactors, p ≤ C := by
  have ne := Nat.nonempty_primeFactors.mpr hk
  let q := k.primeFactors.max' ne
  have hq : q ∈ k.primeFactors := Finset.max'_mem _ _
  have hq' : q ∈ k.primeFactorsList := by
    rwa [← Nat.toFinset_factors, List.mem_toFinset] at hq
  have largest (p : ℕ) (hp : p ∈ k.primeFactors) : p ≤ q := Finset.le_max' _ _ hp
  have hqp := Nat.prime_of_mem_primeFactorsList hq'
  have dpos : 0 < arithmeticDerivative k := by
    have dvd := Nat.dvd_of_mem_primeFactorsList hq'
    have epos := hqp.factorization_pos_of_dvd (by omega : k ≠ 0) dvd
    exact lt_of_lt_of_le (Nat.mul_pos epos (Nat.div_pos (Nat.le_of_dvd (by omega) dvd) hqp.pos))
      (Finset.single_le_sum (f := fun p => k.factorization p * (k/p)) (fun _ _ => Nat.zero_le _) hq)
  have logbound : primorial (q-1) ≤ primorialLog k := by
    have epos := hqp.factorization_pos_of_dvd (by omega : k ≠ 0) (Nat.dvd_of_mem_primeFactorsList hq')
    exact (Nat.le_mul_of_pos_left _ epos).trans (Finset.single_le_sum
      (f := fun p => k.factorization p * primorial (p-1)) (fun _ _ => Nat.zero_le _) hq)
  have dupper := derivative_bound (by omega : k ≠ 0) hl (q:=q) (fun p hp => largest p
    ((Nat.toFinset_factors k) ▸ (List.mem_toFinset.mpr hp))) hqp.pos
  have qbound : q ≤ C := by
    by_contra! H
    have h := propagate size base (q-1) (by omega)
    rw [Nat.sub_add_cancel (by have := hqp.pos; omega)] at h
    exact (not_lt_of_ge ((logbound.trans (Nat.le_of_dvd dpos hd)).trans dupper)) h
  exact fun p hp => (largest p hp).trans qbound

/-- Increasing prime factors can be listed without enumerating all natural numbers. -/
def words : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, ps => [] :: ps.flatMap (fun p =>
      (words n (ps.filter (p ≤ ·))).map (p :: ·))

theorem mem_words {l ps : List ℕ} {n : ℕ} (hlen : l.length ≤ n)
    (hs : l.Pairwise (· ≤ ·)) (hm : ∀ p ∈ l, p ∈ ps) : l ∈ words n ps := by
  induction n generalizing l ps with
  | zero =>
    have h : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h, words]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons a l =>
      rw [words]
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨a, hm a (by simp), List.mem_map.mpr ⟨l, ?_, rfl⟩⟩
      apply ih (by simpa using hlen) (List.pairwise_cons.mp hs).2
      intro p hp
      exact List.mem_filter.mpr ⟨hm p (by simp [hp]),
        decide_eq_true ((List.pairwise_cons.mp hs).1 p hp)⟩

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23]

theorem mem_smallPrimes {p : ℕ} (hp : p.Prime) (h : p ≤ 23) : p ∈ smallPrimes := by
  have all : ∀ x : Fin 24, (x : ℕ).Prime → (x : ℕ) ∈ smallPrimes := by decide
  exact all ⟨p, by omega⟩ hp

/-- Cached primorials for the finite certificate. -/
def weight : ℕ → ℕ
  | 2 => 1 | 3 => 2 | 5 => 6 | 7 => 30 | 11 => 210 | 13 => 2310
  | 17 => 30030 | 19 => 510510 | 23 => 9699690 | _ => 0

theorem weight_eq {p : ℕ} (h : p ∈ smallPrimes) : weight p = primorial (p-1) := by
  have all : ∀ x ∈ smallPrimes, weight x = primorial (x-1) := by decide
  exact all p h

def keep (l : List ℕ) : Bool :=
  let k := l.prod
  decide (1 < k ∧ ¬ 4 ∣ k ∧ ¬ 27 ∣ k ∧ ¬ 3125 ∣ k ∧
    (l.map weight).sum ∣ (l.map (k / ·)).sum)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem candidates :
    (((words 5 smallPrimes).filter keep).map List.prod) = [2,10,1250,686,225,15,5005] := by
  decide +kernel

theorem classify_five {k : ℕ} (hk : 1 < k) (hlen : k.primeFactorsList.length ≤ 5)
    (hpow : ∀ p : ℕ, p.Prime → ¬p^p ∣ k)
    (hd : primorialLog k ∣ arithmeticDerivative k) : k ∈ [2,10,1250,686,225,15,5005] := by
  have bound := prime_bound (t := 4) (C := 23) hk hlen hd (by decide) (by decide)
  have hp (p : ℕ) (hm : p ∈ k.primeFactorsList) : p ∈ smallPrimes := by
    apply mem_smallPrimes (Nat.prime_of_mem_primeFactorsList hm)
    exact bound p ((Nat.toFinset_factors k) ▸ (List.mem_toFinset.mpr hm))
  have mem := mem_words hlen (Nat.primeFactorsList_sorted k).pairwise hp
  have prod := Nat.prod_primeFactorsList (by omega : k ≠ 0)
  have logEq : k.primeFactorsList.map weight =
      k.primeFactorsList.map (fun p => primorial (p-1)) :=
    List.map_congr_left fun p h => weight_eq (hp p h)
  have good : keep k.primeFactorsList = true := by
    simp only [keep, prod, logEq, ← derivative_eq_list, ← log_eq_list, decide_eq_true_eq]
    exact ⟨hk, hpow 2 (by decide), hpow 3 (by decide), hpow 5 (by decide), hd⟩
  rw [← candidates]
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem, good⟩, prod⟩

/-- All seven candidates satisfy the original divisibility and exponent conditions. -/
theorem listed_are_terms {k : ℕ} (hm : k ∈ [2,10,1250,686,225,15,5005]) :
    1 < k ∧ k.primeFactorsList.length ≤ 5 ∧ (∀ p : ℕ, p.Prime → ¬p^p ∣ k) ∧
      primorialLog k ∣ arithmeticDerivative k := by
  have finite : ∀ n ∈ ([2,10,1250,686,225,15,5005] : List ℕ),
      1 < n ∧ n.primeFactorsList.length ≤ 5 ∧
      (∀ p ∈ n.primeFactorsList, n.primeFactorsList.count p < p) ∧
      (n.primeFactorsList.map (fun p => primorial (p-1))).sum ∣
        (n.primeFactorsList.map (n / ·)).sum := by decide +kernel
  obtain ⟨h1, hl, hcap, hd⟩ := finite k hm
  refine ⟨h1, hl, ?_, by simpa only [log_eq_list, derivative_eq_list] using hd⟩
  intro p hp hbad
  have hpk := (dvd_pow_self p hp.ne_zero).trans hbad
  have he := (hp.pow_dvd_iff_le_factorization (by omega : k ≠ 0)).mp hbad
  have mem := Nat.mem_primeFactors.mpr ⟨hp,hpk,by omega⟩
  rw [← Nat.toFinset_factors, List.mem_toFinset] at mem
  exact (by simpa [Nat.primeFactorsList_count_eq] using hcap p mem : k.factorization p < p).not_ge he

theorem main_five {k : ℕ} (hk : 1 < k) (hlen : k.primeFactorsList.length ≤ 5)
    (hpow : ∀ p : ℕ, p.Prime → ¬p^p ∣ k) (hd : primorialLog k ∣ arithmeticDerivative k) :
    arithmeticDerivative k / primorialLog k = 1 ↔ Squarefree k := by
  have hm := classify_five hk hlen hpow hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rw [derivative_eq_list, log_eq_list, Nat.squarefree_iff_nodup_primeFactorsList (by omega : k ≠ 0)]
  rcases hm with h|h|h|h|h|h|h <;> subst k <;> decide +kernel


end A400171
