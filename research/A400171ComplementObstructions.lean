import research.A400171Residues
import research.A400171Complement
import Mathlib

namespace A400171
open OMA.S_oeis_a400171 Finset

/-- Write the logarithm of a primorial without factoring the large product. -/
theorem log_primorial_sum (q : ℕ) :
    primorialLog (primorial q) = ∑ p ∈ q.primesLE, primorial (p-1) := by
  unfold primorialLog
  rw [primeFactors_primorial]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hp
  rw [Nat.factorization_eq_one_of_squarefree (squarefree_primorial q) prime
    (prime.dvd_primorial_iff.mpr le), one_mul]

/-- All terms beyond p vanish modulo p. -/
theorem log_primorial_residue {p q : ℕ} (hp : p.Prime) (le : p ≤ q) :
    primorialLog (primorial q) ≡ primorialLog (primorial p) [MOD p] := by
  have res := log_prefix_residue (primorial q) hp
  have filter : (primorial q).primeFactors.filter (· ≤ p) = p.primesLE := by
    rw [primeFactors_primorial]
    ext s
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hs⟩, sp⟩
      exact ⟨sp, hs⟩
    · rintro ⟨sp, hs⟩
      exact ⟨⟨sp.trans le, hs⟩, sp⟩
  rw [filter] at res
  rw [log_primorial_sum p]
  convert res using 1
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨sp, sprime⟩ := Nat.mem_primesLE.mp hs
  rw [Nat.factorization_eq_one_of_squarefree (squarefree_primorial q) sprime
    (sprime.dvd_primorial_iff.mpr (sp.trans le)), one_mul]

/-- A finite prefix congruence excludes every later primorial with this fixed
omitted product, regardless of the size of the largest prime. -/
theorem omitted_product_obstruction {p q k m : ℕ} (hp : p.Prime) (le : p ≤ q)
    (miss : ¬p ∣ m) (prefixCongruence : primorialLog (primorial p) ≡ primorialLog m [MOD p])
    (prod : k*m = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) : False := by
  have nz : k*m ≠ 0 := by rw [prod]; exact primorial_ne_zero q
  have kn := left_ne_zero_of_mul nz
  have mn := right_ne_zero_of_mul nz
  have pk : p ∣ k := (hp.dvd_mul.mp (prod ▸ hp.dvd_primorial_iff.mpr le)).resolve_right miss
  have sf : Squarefree k := by
    intro x hx
    apply squarefree_primorial q x
    exact hx.trans (by rw [← prod]; exact dvd_mul_right k m)
  have logs := log_mul kn mn
  rw [prod] at logs
  have residue := (log_primorial_residue hp le).trans prefixCongruence
  rw [logs] at residue
  have zero : primorialLog k ≡ 0 [MOD p] := by
    exact Nat.ModEq.add_right_cancel' (primorialLog m) (by simpa using residue)
  have logdiv : p ∣ primorialLog k := Nat.modEq_zero_iff_dvd.mp zero
  exact single_not_dvd_derivative hp pk
    (by simpa [pow_two] using Nat.squarefree_iff_prime_squarefree.mp sf p hp) kn (logdiv.trans divides)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem omitted_two_obstruction {q k : ℕ} (large : 523 ≤ q)
    (prod : k*2 = primorial q) : ¬primorialLog k ∣ arithmeticDerivative k := by
  intro hd
  apply omitted_product_obstruction (p:=523) (m:=2) (by decide +kernel) large
    (by decide +kernel) ?_ prod hd
  rw [log_primorial_sum]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem omitted_three_obstruction {q k : ℕ} (large : 463 ≤ q)
    (prod : k*3 = primorial q) : ¬primorialLog k ∣ arithmeticDerivative k := by
  intro hd
  apply omitted_product_obstruction (p:=463) (m:=3) (by decide +kernel) large
    (by decide +kernel) ?_ prod hd
  rw [log_primorial_sum]
  decide +kernel


/-- Every eligible squarefree primorial quotient with q at least three omits
at least one of the primes two and three. -/
theorem omitted_product_two_or_three {q k m : ℕ} (large : 3 ≤ q)
    (prod : k*m = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) :
    2 ∣ m ∨ 3 ∣ m := by
  have kn : k ≠ 0 := left_ne_zero_of_mul (by rw [prod]; exact primorial_ne_zero q)
  have sf : Squarefree k := by
    intro x hx
    exact squarefree_primorial q x (hx.trans (by rw [← prod]; exact dvd_mul_right k m))
  by_contra neither
  push_neg at neither
  have d2 : 2 ∣ k*m := prod ▸ Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2 ≤ q)
  have d3 : 3 ∣ k*m := prod ▸ Nat.prime_three.dvd_primorial_iff.mpr large
  have k2 := (Nat.prime_two.dvd_mul.mp d2).resolve_right neither.1
  have k3 := (Nat.prime_three.dvd_mul.mp d3).resolve_right neither.2
  have six : 6 ∣ k := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd k2 k3
  have nine := six_forces_nine kn
    (by simpa using Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two) six divides
  exact Nat.squarefree_iff_prime_squarefree.mp sf 3 Nat.prime_three nine

/-- The obstruction yields an absolute bound, with no initial bound on q,
when the omitted product has at most one distinct prime factor. -/
theorem prime_power_complement_bound {q k m : ℕ} (shape : m = 1 ∨ IsPrimePow m)
    (prod : k*m = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) : q < 523 := by
  by_contra large
  have big : 523 ≤ q := by omega
  have small := omitted_product_two_or_three (by omega : 3 ≤ q) prod divides
  have sf : Squarefree m := by
    intro x hx
    exact squarefree_primorial q x (hx.trans (by rw [← prod]; exact dvd_mul_left m k))
  rcases shape with hm | hm
  · subst m
    exact small.elim Nat.prime_two.not_dvd_one Nat.prime_three.not_dvd_one
  · have prime := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨sf, hm⟩
    rcases small with two | three
    · have eq : m = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp two).symm
      subst m
      exact omitted_two_obstruction big prod divides
    · have eq : m = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp three).symm
      subst m
      exact omitted_three_obstruction (by omega : 463 ≤ q) prod divides

end A400171
#print axioms A400171.omitted_two_obstruction
#print axioms A400171.omitted_three_obstruction

#print axioms A400171.prime_power_complement_bound
