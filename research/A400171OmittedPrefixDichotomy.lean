import research.A400171SmallOmittedPair

namespace A400171
open OMA.S_oeis_a400171 Finset

/-- Once an omitted divisor is in the eighty-family table, any valid larger
omitted product must add another prime at most 8807. -/
theorem classified_divisor_forces_small_tail {q k m c : ℕ} (large : 8807 ≤ q)
    (shape : c ∈ obstructionData80.map Prod.fst) (cm : c ∣ m)
    (prod : k*m = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) :
    ∃ s ∈ (m/c).primeFactors, s ≤ 8807 := by
  obtain ⟨p,hp,bound,absent,residue⟩ := eighty_obstruction_witness shape
  have factor : c*(m/c) = m := Nat.mul_div_cancel' cm
  obtain ⟨s,member,small⟩ := omitted_tail_has_small_prime (q:=q) (k:=k) (m:=c) (r:=m/c) hp (by omega) absent residue
    (by rwa [factor]) divides
  exact ⟨s,member,small.trans bound⟩

/-- A valid omitted product either contains one of the explicit 106 unresolved
pairs, or omits at least three distinct primes no larger than 8807. The total
number and size of its other factors are unrestricted. -/
theorem omitted_prefix_dichotomy {q k m : ℕ} (large : 8807 ≤ q)
    (prod : k*m = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) :
    (∃ c ∈ remainingTwoPrimeCandidates, c ∣ m) ∨
      3 ≤ (m.primeFactors.filter (· ≤ 8807)).card := by
  obtain ⟨a,b,ha,hb,hab,abm,shape⟩ := omitted_small_pair (by omega) prod divides
  have candidate := bounded_pair_mem_candidates hb hab shape
  by_cases classified : a*b ∈ obstructionData80.map Prod.fst
  · right
    have mn : m ≠ 0 := right_ne_zero_of_mul (by rw [prod]; exact primorial_ne_zero q)
    have sf : Squarefree m := (squarefree_primorial q).squarefree_of_dvd
      (by rw [← prod]; exact dvd_mul_left _ _)
    have factor : (a*b)*(m/(a*b)) = m := Nat.mul_div_cancel' abm
    have cop := Nat.coprime_of_squarefree_mul (factor.symm ▸ sf)
    obtain ⟨c,member,bound⟩ := classified_divisor_forces_small_tail large classified abm prod divides
    have hc := Nat.prime_of_mem_primeFactors member
    have cd := Nat.dvd_of_mem_primeFactors member
    have absent : ¬c ∣ a*b := fun div => hc.ne_one (Nat.eq_one_of_dvd_coprimes cop div cd)
    have hac : a ≠ c := by
      intro eq
      apply absent
      rw [← eq]
      exact dvd_mul_right a b
    have hbc : b ≠ c := by
      intro eq
      apply absent
      rw [← eq]
      exact dvd_mul_left b a
    have am : a ∣ m := (dvd_mul_right a b).trans abm
    have bm : b ∣ m := (dvd_mul_left b a).trans abm
    have cm : c ∣ m := cd.trans (Nat.div_dvd_of_dvd abm)
    have smalla : a ≤ 8807 := by rcases shape with ⟨eq,_⟩ | ⟨eq,_⟩ <;> omega
    have smallb : b ≤ 8807 := by rcases shape with ⟨_,le⟩ | ⟨_,le⟩ <;> omega
    have sub : ({a,b,c} : Finset ℕ) ⊆ m.primeFactors.filter (· ≤ 8807) := by
      intro x mem
      simp only [mem_insert, mem_singleton] at mem
      rcases mem with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ha,am,mn⟩,smalla⟩
      · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hb,bm,mn⟩,smallb⟩
      · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hc,cm,mn⟩,bound⟩
    calc
      3 = ({a,b,c} : Finset ℕ).card := by simp [hab,hac,hbc]
      _ ≤ (m.primeFactors.filter (· ≤ 8807)).card := card_le_card sub
  · left
    exact ⟨a*b, mem_sdiff.mpr ⟨candidate, by simpa only [List.mem_toFinset] using classified⟩, abm⟩

end A400171
#print axioms A400171.classified_divisor_forces_small_tail
#print axioms A400171.omitted_prefix_dichotomy
