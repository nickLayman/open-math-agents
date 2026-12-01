import research.A400171ObstructionTail
import research.A400171RemainingTwoPrime

namespace A400171
open OMA.S_oeis_a400171 Finset

/-- A fixed obstruction for an omitted prime forces a distinct companion
among the omitted factors, even when arbitrarily many factors are omitted. -/
theorem omitted_prime_has_small_companion {a p q k m : ℕ}
    (ha : a.Prime) (hp : p.Prime) (le : p ≤ q) (absent : ¬p ∣ a)
    (residue : primorialLog (primorial p) ≡ primorialLog a [MOD p])
    (am : a ∣ m) (prod : k*m = primorial q)
    (divides : primorialLog k ∣ arithmeticDerivative k) :
    ∃ b, b.Prime ∧ a ≠ b ∧ a*b ∣ m ∧ b ≤ p := by
  have factor : a*(m/a) = m := Nat.mul_div_cancel' am
  have sf : Squarefree m := (squarefree_primorial q).squarefree_of_dvd
    (by rw [← prod]; exact dvd_mul_left _ _)
  have cop : a.Coprime (m/a) := Nat.coprime_of_squarefree_mul (factor.symm ▸ sf)
  obtain ⟨b, member, small⟩ := omitted_tail_has_small_prime hp le absent residue
    (by rwa [factor]) divides
  have hb := Nat.prime_of_mem_primeFactors member
  have bd := Nat.dvd_of_mem_primeFactors member
  have ne : a ≠ b := by
    intro eq
    exact (ha.coprime_iff_not_dvd.mp cop) (eq ▸ bd)
  refine ⟨b, hb, ne, ?_, small⟩
  rw [← factor]
  exact Nat.mul_dvd_mul_left a bd

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Every valid omitted product for q≥523 contains a pair 2*b with b≤523,
or a pair 3*b with b≤463. No bound on its other omitted prime factors. -/
theorem omitted_small_pair {q k m : ℕ} (large : 523 ≤ q)
    (prod : k*m = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) :
    ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a*b ∣ m ∧
      ((a = 2 ∧ b ≤ 523) ∨ (a = 3 ∧ b ≤ 463)) := by
  rcases omitted_product_two_or_three (by omega) prod divides with two | three
  · have residue : primorialLog (primorial 523) ≡ primorialLog 2 [MOD 523] := by
      rw [log_primorial_sum]
      decide +kernel
    obtain ⟨b, hb, ne, bd, small⟩ := omitted_prime_has_small_companion
      Nat.prime_two (by norm_num : Nat.Prime 523) large (by norm_num) residue two prod divides
    exact ⟨2,b,Nat.prime_two,hb,ne,bd,Or.inl ⟨rfl,small⟩⟩
  · have residue : primorialLog (primorial 463) ≡ primorialLog 3 [MOD 463] := by
      rw [log_primorial_sum]
      decide +kernel
    obtain ⟨b, hb, ne, bd, small⟩ := omitted_prime_has_small_companion
      Nat.prime_three (by norm_num : Nat.Prime 463) (by omega) (by norm_num) residue three prod divides
    exact ⟨3,b,Nat.prime_three,hb,ne,bd,Or.inr ⟨rfl,small⟩⟩

set_option maxRecDepth 20000 in
theorem bounded_pair_mem_candidates {a b : ℕ} (hb : b.Prime) (ne : a ≠ b)
    (shape : (a = 2 ∧ b ≤ 523) ∨ (a = 3 ∧ b ≤ 463)) :
    a*b ∈ twoPrimeCandidates := by
  rcases shape with ⟨rfl, bound⟩ | ⟨rfl, bound⟩
  · apply mem_union_left
    apply mem_image_of_mem
    apply mem_erase.mpr
    refine ⟨Ne.symm ne, ?_⟩
    change b ∈ (range (523+1)).filter (fun p => 2 ≤ p ∧ p.minFac = p)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_def_minFac.mp hb⟩
  · apply mem_union_right
    apply mem_image_of_mem
    apply mem_erase.mpr
    refine ⟨Ne.symm ne, ?_⟩
    change b ∈ (range (463+1)).filter (fun p => 2 ≤ p ∧ p.minFac = p)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_def_minFac.mp hb⟩


/-- The same 186 candidate pairs occur as divisors of every sufficiently
large valid omitted product, regardless of its total number of factors. -/
theorem omitted_product_has_candidate_pair {q k m : ℕ} (large : 523 ≤ q)
    (prod : k*m = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) :
    ∃ c ∈ twoPrimeCandidates, c ∣ m := by
  obtain ⟨a,b,ha,hb,ne,div,shape⟩ := omitted_small_pair large prod divides
  exact ⟨a*b, bounded_pair_mem_candidates hb ne shape, div⟩

end A400171
#print axioms A400171.omitted_prime_has_small_companion
#print axioms A400171.omitted_small_pair
#print axioms A400171.omitted_product_has_candidate_pair
#print axioms A400171.bounded_pair_mem_candidates
