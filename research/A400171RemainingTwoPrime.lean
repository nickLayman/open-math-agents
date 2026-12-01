import research.A400171TwoPrimeComplement
import research.A400171EightyClassified

namespace A400171
open OMA.S_oeis_a400171 Finset

private def boundedPrimes (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun p => 2 ≤ p ∧ p.minFac = p

private theorem mem_boundedPrimes {p n : ℕ} :
    p ∈ boundedPrimes n ↔ p.Prime ∧ p ≤ n := by
  simp only [boundedPrimes, mem_filter, mem_range]
  constructor
  · rintro ⟨small, prime⟩
    exact ⟨Nat.prime_def_minFac.mpr prime, by omega⟩
  · rintro ⟨prime, small⟩
    exact ⟨by omega, Nat.prime_def_minFac.mp prime⟩

/-- Every possible product of two omitted primes lies in this finite set. -/
def twoPrimeCandidates : Finset ℕ :=
  ((boundedPrimes 523).erase 2).image (2 * ·) ∪
    ((boundedPrimes 463).erase 3).image (3 * ·)

/-- The explicitly remaining omitted products after the eighty-family theorem. -/
def remainingTwoPrimeCandidates : Finset ℕ :=
  twoPrimeCandidates \ (obstructionData80.map Prod.fst).toFinset

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem two_prime_candidate_count : twoPrimeCandidates.card = 186 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem remaining_two_prime_count : remainingTwoPrimeCandidates.card = 106 := by
  decide +kernel

theorem two_prime_complement_mem_candidates {q k a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (prod : k*(a*b) = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) :
    a*b ∈ twoPrimeCandidates := by
  have md : a*b ∣ primorial q := by rw [← prod]; exact dvd_mul_left _ _
  have sf : Squarefree (a*b) := (squarefree_primorial q).squarefree_of_dvd md
  have cop := Nat.coprime_of_squarefree_mul sf
  have distinct : a ≠ b := by
    intro eq
    subst b
    have one : a = 1 := by simpa using cop
    exact ha.ne_one one
  have large : 3 ≤ q := by
    by_contra small
    have up : primorial q ≤ 2 := by
      have := primorial_mono (by omega : q ≤ 2)
      simpa using this
    have low : 4 ≤ a*b := Nat.mul_le_mul ha.two_le hb.two_le
    have := Nat.le_of_dvd (primorial_pos q) md
    omega
  have two_case {r : ℕ} (hr : r.Prime) (ne : r ≠ 2)
      (pr : k*(2*r) = primorial q) : 2*r ∈ twoPrimeCandidates := by
    apply mem_union_left
    apply mem_image_of_mem
    exact mem_erase.mpr ⟨ne, mem_boundedPrimes.mpr ⟨hr, omitted_two_prime_bound hr pr divides⟩⟩
  have three_case {r : ℕ} (hr : r.Prime) (ne : r ≠ 3)
      (pr : k*(3*r) = primorial q) : 3*r ∈ twoPrimeCandidates := by
    apply mem_union_right
    apply mem_image_of_mem
    exact mem_erase.mpr ⟨ne, mem_boundedPrimes.mpr ⟨hr, omitted_three_prime_bound hr pr divides⟩⟩
  rcases omitted_product_two_or_three large prod divides with two | three
  · rcases Nat.prime_two.dvd_mul.mp two with ad | bd
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ha).mp ad
      subst a
      exact two_case hb (Ne.symm distinct) prod
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hb).mp bd
      subst b
      simpa [Nat.mul_comm] using two_case ha distinct (by simpa [Nat.mul_comm] using prod)
  · rcases Nat.prime_three.dvd_mul.mp three with ad | bd
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp ad
      subst a
      exact three_case hb (Ne.symm distinct) prod
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hb).mp bd
      subst b
      simpa [Nat.mul_comm] using three_case ha distinct (by simpa [Nat.mul_comm] using prod)

/-- No initial bound on q or k: a two-prime omitted product either yields one
of the three classified values of k, or belongs to the explicit 106-case remainder. -/
theorem classify_or_remaining_two_prime {q k a b : ℕ} (hq : q.Prime) (hk : 1 < k)
    (ha : a.Prime) (hb : b.Prime) (prod : k*(a*b) = primorial q)
    (divides : primorialLog k ∣ arithmeticDerivative k) :
    k ∈ ({2,10,5005} : Finset ℕ) ∨ a*b ∈ remainingTwoPrimeCandidates := by
  by_cases shape : a*b ∈ obstructionData80.map Prod.fst
  · exact Or.inl (classify_eighty_obstruction_complements hq hk shape prod divides)
  · exact Or.inr (mem_sdiff.mpr ⟨two_prime_complement_mem_candidates ha hb prod divides,
      by simpa only [List.mem_toFinset] using shape⟩)

end A400171
#print axioms A400171.two_prime_candidate_count
#print axioms A400171.remaining_two_prime_count
#print axioms A400171.two_prime_complement_mem_candidates
#print axioms A400171.classify_or_remaining_two_prime
