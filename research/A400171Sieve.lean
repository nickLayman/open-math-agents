import A400171Residues
import A400171Complement

/-!
# Certifying bounded prime support in OEIS A400171
Any counterexample has quotient coprime to k. At each prime factor p of such a
term the partial logarithm is divisible by p precisely when p occurs at least
twice. An ascending enumeration of exponents can therefore discard most digits
before computing the whole factorization.
-/

namespace A400171
open OMA.S_oeis_a400171 Finset

private theorem derivative_prime {p : ℕ} (hp : p.Prime) : arithmeticDerivative p = 1 := by
  simp [arithmeticDerivative, hp, Nat.div_self hp.pos]

private theorem derivative_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    arithmeticDerivative (p^e) = e*p^(e-1) := by
  induction e with
  | zero => simp [arithmeticDerivative]
  | succ n ih =>
    rw [pow_succ, derivative_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero, derivative_prime hp, ih]
    cases n with
    | zero => simp
    | succ a => simp [pow_succ, Nat.add_mul]; ring

private def prefixProd (k n : ℕ) := ∏ p ∈ range n, p^(k.factorization p)
def prefixLog (k n : ℕ) := ∑ p ∈ range n, k.factorization p * primorial (p-1)

private theorem prefixProd_pos (k n : ℕ) : 0 < prefixProd k n := by
  apply Finset.prod_pos
  intro p _
  rcases eq_or_ne p 0 with rfl|h
  · simp
  · exact Nat.pow_pos (by omega)

theorem prefixLog_mod {k p : ℕ} (hp : p.Prime) :
    primorialLog k ≡ prefixLog k (p+1) [MOD p] := by
  have h := log_prefix_residue k hp
  convert h using 1
  unfold prefixLog
  symm
  apply Finset.sum_subset
  · intro q hq
    exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega)
  · intro q hq hnot
    have outside : q ∉ k.primeFactors := fun hmem =>
      hnot (Finset.mem_filter.mpr ⟨hmem, by have := Finset.mem_range.mp hq; omega⟩)
    have hz : k.factorization q = 0 := by
      by_contra! hn
      exact outside (Finsupp.mem_support_iff.mpr hn)
    simp [hz]

private theorem completed_prod {k N : ℕ} (hk : k ≠ 0) (cover : k.primeFactors ⊆ range N) :
    prefixProd k N = k := by
  apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization hk).symm
  unfold prefixProd
  symm
  apply Finset.prod_subset cover
  intro p _ hp
  have hz : k.factorization p = 0 := by
    by_contra! hn
    exact hp (Finsupp.mem_support_iff.mpr hn)
  simp [hz]

private theorem completed_log {k N : ℕ} (cover : k.primeFactors ⊆ range N) :
    prefixLog k N = primorialLog k := by
  symm
  apply Finset.sum_subset cover
  intro p _ hp
  have hz : k.factorization p = 0 := by
    by_contra! hn
    exact hp (Finsupp.mem_support_iff.mpr hn)
  simp [hz]

theorem squarefree_coprime_quotient {k : ℕ} (sf : Squarefree k)
    (hd : primorialLog k ∣ arithmeticDerivative k) :
    k.Coprime (arithmeticDerivative k / primorialLog k) := by
  by_contra hn
  obtain ⟨p,hp,pk,pQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have sq := Nat.squarefree_iff_prime_squarefree.mp sf p hp
  exact single_not_dvd_derivative hp pk (by simpa [pow_two] using sq) sf.ne_zero
    (pQ.trans (Nat.div_dvd_of_dvd hd))

theorem local_digit {k p : ℕ} (hk : k ≠ 0) (hp : p.Prime) (hpk : p ∣ k)
    (hd : primorialLog k ∣ arithmeticDerivative k)
    (hc : k.Coprime (arithmeticDerivative k / primorialLog k)) :
    p ∣ prefixLog k (p+1) ↔ 2 ≤ k.factorization p := by
  have filter := (prefixLog_mod (k:=k) hp).dvd_iff (dvd_refl _)
  have nQ : ¬p ∣ arithmeticDerivative k / primorialLog k := fun h =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpk,h⟩) hc
  rw [← filter, ← hp.pow_dvd_iff_le_factorization hk]
  constructor
  · intro h
    by_contra bad
    exact single_not_dvd_derivative hp hpk bad hk (h.trans hd)
  · intro sq
    have d := square_dvd_derivative hp sq hk
    rw [← Nat.mul_div_cancel' hd] at d
    exact (hp.dvd_mul.mp d).resolve_right nQ

private def scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, v, d, l => decide (1 < v → l ∣ d → v.Coprime (d/l) → v ∈ [2,10,15,5005])
  | t+1, p, v, d, l =>
    if p.Prime then (List.range p).all (fun e =>
      let z := l + e * primorial (p-1)
      if e = 0 ∨ (p ∣ z ↔ 2 ≤ e) then
        scan t (p+1) (v*p^e) (p^e*d + v*(e*p^(e-1))) z
      else true)
    else scan t (p+1) v d l

private theorem trace_scan {k : ℕ} (hk : 1 < k) (cap : ∀ p : ℕ, p.Prime → ¬p^p ∣ k)
    (hd : primorialLog k ∣ arithmeticDerivative k)
    (hc : k.Coprime (arithmeticDerivative k / primorialLog k))
    (t p : ℕ) (cover : k.primeFactors ⊆ range (p+t))
    (ok : scan t p (prefixProd k p) (arithmeticDerivative (prefixProd k p)) (prefixLog k p)) :
    k ∈ [2,10,15,5005] := by
  induction t generalizing p with
  | zero =>
    simp only [Nat.add_zero] at cover
    rw [scan, completed_prod (by omega) cover, completed_log cover] at ok
    exact (of_decide_eq_true ok) hk hd hc
  | succ t ih =>
    have cv : k.primeFactors ⊆ range (p+1+t) := by convert cover using 2; omega
    let e := k.factorization p
    have val : prefixProd k (p+1) = prefixProd k p * p^e := by simp only [prefixProd, e, Finset.prod_range_succ]
    have logInc : prefixLog k (p+1) = prefixLog k p + e * primorial (p-1) := by simp only [prefixLog, e, Finset.sum_range_succ]
    apply ih (p+1) cv
    rw [scan] at ok
    split at ok
    next hp =>
      have he : e < p := lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization (by omega : k ≠ 0)).mpr (cap p hp))
      have chosen := List.all_eq_true.mp ok e (List.mem_range.mpr he)
      have valid : e = 0 ∨ (p ∣ prefixLog k p + e * primorial (p-1) ↔ 2 ≤ e) := by
        rcases Nat.eq_zero_or_pos e with h|h
        · exact Or.inl h
        · exact Or.inr (logInc ▸ local_digit (by omega) hp
            ((hp.dvd_iff_one_le_factorization (by omega : k ≠ 0)).mpr h) hd hc)
      simp only [if_pos valid] at chosen
      rw [val, derivative_mul (prefixProd_pos _ _).ne' (pow_ne_zero _ hp.ne_zero),
        derivative_prime_pow hp, logInc]
      exact chosen
    next hp =>
      have he : e = 0 := Nat.factorization_eq_zero_of_not_prime k hp
      simp only [val, logInc, he, pow_zero, mul_one, zero_mul, add_zero]
      exact ok

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem certificate : scan 24 0 1 0 0 = true := by decide +kernel

theorem classify_coprime_small_support {k : ℕ} (hk : 1 < k)
    (cap : ∀ p : ℕ, p.Prime → ¬p^p ∣ k) (hd : primorialLog k ∣ arithmeticDerivative k)
    (hc : k.Coprime (arithmeticDerivative k / primorialLog k))
    (bound : ∀ p ∈ k.primeFactors, p ≤ 23) : k ∈ [2,10,15,5005] := by
  apply trace_scan hk cap hd hc 24 0 (fun p hm => Finset.mem_range.mpr (by have := bound p hm; omega))
  simpa [prefixProd, prefixLog, arithmeticDerivative] using certificate

theorem main_small_support {k : ℕ} (hk : 1 < k)
    (cap : ∀ p : ℕ, p.Prime → ¬p^p ∣ k) (hd : primorialLog k ∣ arithmeticDerivative k)
    (bound : ∀ p ∈ k.primeFactors, p ≤ 23) :
    arithmeticDerivative k / primorialLog k = 1 ↔ Squarefree k := by
  by_cases hc : k.Coprime (arithmeticDerivative k / primorialLog k)
  · have mem := classify_coprime_small_support hk cap hd hc bound
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    have deriv (n : ℕ) : arithmeticDerivative n = (n.primeFactorsList.map (n / ·)).sum := by
      rw [Finset.sum_list_map_count]
      simp [arithmeticDerivative, Nat.primeFactorsList_count_eq]
    have log (n : ℕ) : primorialLog n = (n.primeFactorsList.map (fun p => primorial (p-1))).sum := by
      rw [Finset.sum_list_map_count]
      simp [primorialLog, Nat.primeFactorsList_count_eq]
    rw [deriv, log, Nat.squarefree_iff_nodup_primeFactorsList (by omega : k ≠ 0)]
    rcases mem with h|h|h|h <;> subst k <;> decide +kernel
  · exact ⟨fun h => (hc (h ▸ Nat.coprime_one_right _)).elim,
      fun sf => (hc (squarefree_coprime_quotient sf hd)).elim⟩

end A400171
