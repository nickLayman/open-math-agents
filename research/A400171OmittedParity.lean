import research.A400171ComplementObstructions

namespace A400171
open OMA.S_oeis_a400171 Finset

/-- For an odd squarefree integer, every summand of its arithmetic derivative
is odd, whereas its primorial logarithm is even. -/
theorem odd_squarefree_solution_even_factors {k : ℕ} (odd : Odd k) (sf : Squarefree k)
    (divides : primorialLog k ∣ arithmeticDerivative k) : Even k.primeFactors.card := by
  have logdiv : 2 ∣ primorialLog k := by
    unfold primorialLog
    apply Finset.dvd_sum
    intro p member
    obtain ⟨hp,pd,_⟩ := Nat.mem_primeFactors.mp member
    have ne := odd.ne_two_of_dvd_nat pd
    have large : 2 ≤ p-1 := by have := hp.two_le; omega
    exact dvd_mul_of_dvd_right (Nat.prime_two.dvd_primorial_iff.mpr large) _
  have derivative : arithmeticDerivative k = ∑ p ∈ k.primeFactors, k/p := by
    unfold arithmeticDerivative
    apply sum_congr rfl
    intro p member
    obtain ⟨hp,pd,_⟩ := Nat.mem_primeFactors.mp member
    rw [Nat.factorization_eq_one_of_squarefree sf hp pd, one_mul]
  have terms : ∀ p ∈ k.primeFactors, Odd (k/p) := by
    intro p member
    exact odd.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors member))
  have equivalence := Finset.even_sum_iff_even_card_odd (s:=k.primeFactors) (fun p => k/p)
  rw [filter_eq_self.mpr terms] at equivalence
  apply equivalence.mp
  rw [← derivative]
  exact even_iff_two_dvd.mpr (logdiv.trans divides)

/-- Whenever two is omitted, the parity of the number of omitted primes
matches the parity of the number of primes in the full primorial. -/
theorem even_omitted_prime_count_parity {q k m : ℕ} (two : 2 ∣ m)
    (prod : k*m = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) :
    Even q.primesLE.card ↔ Even m.primeFactors.card := by
  have sf : Squarefree (k*m) := prod.symm ▸ squarefree_primorial q
  have cop := Nat.coprime_of_squarefree_mul sf
  have odd : Odd k := by
    apply Nat.not_even_iff_odd.mp
    intro even
    exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes cop (even_iff_two_dvd.mp even) two)
  have parity := odd_squarefree_solution_even_factors odd sf.of_mul_left divides
  have cards : q.primesLE.card = k.primeFactors.card + m.primeFactors.card := by
    rw [← primeFactors_primorial, ← prod, cop.primeFactors_mul,
      card_union_of_disjoint cop.disjoint_primeFactors]
  rw [cards, Nat.even_add]
  simp [parity]

/-- In particular, a product omitting exactly two primes, including two,
can be a solution only at a primorial containing an even number of primes. -/
theorem omitted_two_prime_even_index {q k r : ℕ} (hr : r.Prime)
    (prod : k*(2*r) = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) :
    Even q.primesLE.card := by
  have sf : Squarefree (2*r) := (squarefree_primorial q).squarefree_of_dvd
    (by rw [← prod]; exact dvd_mul_left _ _)
  have cop := Nat.coprime_of_squarefree_mul sf
  have ne : r ≠ 2 := by
    intro eq
    subst r
    norm_num at cop
  apply (even_omitted_prime_count_parity (dvd_mul_right 2 r) prod divides).mpr
  rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) hr.ne_zero]
  simp [Nat.prime_two, hr, ne, Ne.symm ne]

end A400171
#print axioms A400171.odd_squarefree_solution_even_factors
#print axioms A400171.even_omitted_prime_count_parity
#print axioms A400171.omitted_two_prime_even_index
