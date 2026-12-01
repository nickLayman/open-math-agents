import OMAStatements.S_oeis_a400171

/-!
# Bounding the omitted primes of a squarefree term of OEIS A400171
The product rule for the arithmetic derivative bounds the product of the missing
primes times the quotient in terms of the largest prime alone.
-/

namespace A400171
open OMA.S_oeis_a400171 Finset

private theorem extend_sum {n : ℕ} {s : Finset ℕ} (hs : n.primeFactors ⊆ s) (f : ℕ → ℕ) :
    ∑ p ∈ n.primeFactors, n.factorization p * f p = ∑ p ∈ s, n.factorization p * f p := by
  apply Finset.sum_subset hs
  intro p _ h
  have hz : n.factorization p = 0 := by
    by_contra! hn
    exact h (Finsupp.mem_support_iff.mpr hn)
  simp [hz]

theorem log_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primorialLog (a*b) = primorialLog a + primorialLog b := by
  unfold primorialLog
  rw [extend_sum (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_left,
    extend_sum (n:=b) (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_right,
    Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by simp [add_mul])

private theorem distribute_term (a b p : ℕ) :
    a.factorization p * (a*b/p) = b * (a.factorization p * (a/p)) := by
  by_cases h : p ∣ a
  · rw [Nat.mul_comm a b, Nat.mul_div_assoc b h]
    ac_rfl
  · simp [Nat.factorization_eq_zero_of_not_dvd h]

theorem derivative_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    arithmeticDerivative (a*b) = b * arithmeticDerivative a + a * arithmeticDerivative b := by
  unfold arithmeticDerivative
  rw [extend_sum (n:=a) (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_left,
    extend_sum (n:=b) (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_right,
    Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finsupp.add_apply, add_mul, distribute_term a b p]
  exact congrArg (_ + ·) (by simpa only [Nat.mul_comm b a] using distribute_term b a p)

theorem squarefree_dvd_primorial_of_bound {k q : ℕ} (sf : Squarefree k)
    (largest : ∀ p ∈ k.primeFactors, p ≤ q) : k ∣ primorial q := by
  have sub : k.primeFactors ⊆ q.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨largest p hp, Nat.prime_of_mem_primeFactors hp⟩
  have h := Finset.prod_dvd_prod_of_subset _ _ id sub
  simpa [primorial_eq_prod_primesLE, Nat.prod_primeFactors_of_squarefree sf] using h

/-- If m is the product of the omitted primes and Q is the quotient, then mQ
is bounded by a single integer depending only on the largest prime q. -/
theorem omitted_product_bound {k q : ℕ} (sf : Squarefree k) (hq : q ∈ k.primeFactors)
    (largest : ∀ p ∈ k.primeFactors, p ≤ q) (hd : primorialLog k ∣ arithmeticDerivative k) :
    (primorial q / k) * (arithmeticDerivative k / primorialLog k) ≤
      arithmeticDerivative (primorial q) / primorial (q-1) := by
  let m := primorial q / k
  let Q := arithmeticDerivative k / primorialLog k
  have d := squarefree_dvd_primorial_of_bound sf largest
  have hm : k*m = primorial q := Nat.mul_div_cancel' d
  have m0 : m ≠ 0 := right_ne_zero_of_mul (show k*m ≠ 0 by rw [hm]; exact primorial_ne_zero q)
  have der := derivative_mul sf.ne_zero m0
  rw [hm] at der
  have logbound : primorial (q-1) ≤ primorialLog k := by
    have exp := Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq)
    have H := Finset.single_le_sum (f:=fun p => k.factorization p * primorial (p-1))
      (fun _ _ => Nat.zero_le _) hq
    simpa only [primorialLog, exp, one_mul] using H
  apply (Nat.le_div_iff_mul_le (primorial_pos _)).mpr
  change (m*Q)*primorial (q-1) ≤ _
  calc
    _ ≤ (m*Q)*primorialLog k := Nat.mul_le_mul_left _ logbound
    _ = m*arithmeticDerivative k := by rw [Nat.mul_assoc, Nat.div_mul_cancel hd]
    _ ≤ arithmeticDerivative (primorial q) := by omega

end A400171
