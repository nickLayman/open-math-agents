import A400171Complement
import A400171Residues

/-!
# Fixed omitted primes in squarefree terms of OEIS A400171
If a retained prime divides the log of a candidate at one cutoff, it continues
to do so at every later cutoff with the same omitted primes. Such a prime is
incompatible with divisibility of the derivative of a squarefree term.
The persistent factor 523 for omitted product 2 is also recorded in OEIS A060389
(C. R. Greathouse IV, 2014). OEIS A225728 records analogous primes for omitted
product 1. The certificates below recompute the residues.
-/

namespace A400171
open OMA.S_oeis_a400171 Finset

private theorem primorial_step (n : ℕ) :
    primorial (n+1) = if (n+1).Prime then primorial n * (n+1) else primorial n := by
  rw [primorial_eq_prod_primesLE, Nat.primesLE_succ, primorial_eq_prod_primesLE]
  by_cases hp : (n+1).Prime
  · have hn : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
    simp only [if_pos hp, Finset.prod_insert hn, Nat.mul_comm (n+1)]
  · simp only [if_neg hp]

structure PrimeSums where
  product : ℕ
  derivative : ℕ
  log : ℕ

private def sums : ℕ → PrimeSums
  | 0 => ⟨1,0,0⟩
  | n+1 =>
    let s := sums n
    if (n+1).Prime then
      ⟨s.product*(n+1), (n+1)*s.derivative+s.product, s.log+s.product⟩
    else s

private theorem sums_eq (n : ℕ) :
    sums n = ⟨primorial n, arithmeticDerivative (primorial n), primorialLog (primorial n)⟩ := by
  induction n with
  | zero => simp [sums, arithmeticDerivative, primorialLog]
  | succ n ih =>
    rw [sums, ih, primorial_step]
    by_cases hp : (n+1).Prime
    · simp only [if_pos hp, derivative_mul (primorial_ne_zero _) hp.ne_zero,
        log_mul (primorial_ne_zero _) hp.ne_zero]
      simp [arithmeticDerivative, primorialLog, hp]
    · simp [hp]

theorem cutoff_log_residue {p : ℕ} (hp : p.Prime) {q : ℕ} (cut : p ≤ q) :
    primorialLog (primorial q) ≡ primorialLog (primorial p) [MOD p] := by
  induction q, cut using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [primorial_step]
    split
    next h =>
      rw [log_mul (primorial_ne_zero _) h.ne_zero]
      have add : primorialLog (n+1) = primorial n := by simp [primorialLog, h]
      rw [add]
      simpa using ih.add (Nat.modEq_zero_iff_dvd.mpr (hp.dvd_primorial_iff.mpr hn))
    next => exact ih

theorem omitted_obstruction {k m p q : ℕ} (sf : Squarefree k) (km : k*m = primorial q)
    (hp : p.Prime) (cut : p ≤ q) (miss : ¬p ∣ m)
    (hit : primorialLog (primorial p) ≡ primorialLog m [MOD p]) :
    ¬primorialLog k ∣ arithmeticDerivative k := by
  have hpP := hp.dvd_primorial_iff.mpr cut
  rw [← km] at hpP
  have pk := (hp.dvd_mul.mp hpP).resolve_right miss
  have m0 := right_ne_zero_of_mul (km.symm ▸ primorial_ne_zero q)
  have congr := (cutoff_log_residue hp cut).trans hit
  rw [← km, log_mul sf.ne_zero m0] at congr
  have z : primorialLog k ≡ 0 [MOD p] :=
    Nat.ModEq.add_right_cancel' (primorialLog m) (by simpa using congr)
  intro hd
  exact single_not_dvd_derivative hp pk
    (by simpa [pow_two] using Nat.squarefree_iff_prime_squarefree.mp sf p hp) sf.ne_zero
    ((Nat.modEq_zero_iff_dvd.mp z).trans hd)

private def smallLog (m : ℕ) := (m.primeFactorsList.map (fun p => primorial (p-1))).sum
private def smallD (m : ℕ) := (m.primeFactorsList.map (m / ·)).sum

private theorem log_eval (m : ℕ) : smallLog m = primorialLog m := by
  simp [smallLog, Finset.sum_list_map_count, primorialLog, Nat.primeFactorsList_count_eq]
private theorem der_eval (m : ℕ) : smallD m = arithmeticDerivative m := by
  simp [smallD, Finset.sum_list_map_count, arithmeticDerivative, Nat.primeFactorsList_count_eq]

set_option maxRecDepth 8000 in
private theorem blocker_info : ∀ p ∈ ([3,11,19,463,523] : List ℕ), Nat.Prime p ∧ p ≤ 523 := by
  decide +kernel

private theorem blockers : ∀ m : Fin 14, 0 < (m:ℕ) → ¬4 ∣ (m:ℕ) → ¬9 ∣ (m:ℕ) →
    ∃ p ∈ ([3,11,19,463,523] : List ℕ), ¬p ∣ (m:ℕ) ∧
      (sums p).log % p = smallLog m % p := by decide +kernel

private def checkCut (q m : ℕ) : Bool :=
  let s := sums q
  let k := s.product/m
  decide (0 < m → m ∣ s.product → 1 < k →
    m * (s.log - smallLog m) ∣ s.derivative - k * smallD m →
    k ∈ ([2,10,15,5005] : List ℕ))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem finiteCuts : ∀ q : Fin 523, ∀ m : Fin 14, checkCut q m := by decide +kernel

/-- The four squarefree terms are the only ones possible with omitted product at
most 13, regardless of the size of the largest prime. -/
theorem squarefree_small_omissions {k q : ℕ} (hk : 1 < k) (sf : Squarefree k)
    (largest : ∀ p ∈ k.primeFactors, p ≤ q) (hd : primorialLog k ∣ arithmeticDerivative k)
    (small : primorial q / k ≤ 13) : k ∈ [2,10,15,5005] := by
  let m := primorial q / k
  have dv := squarefree_dvd_primorial_of_bound sf largest
  have km : k*m = primorial q := Nat.mul_div_cancel' dv
  have m0 : m ≠ 0 := right_ne_zero_of_mul (km.symm ▸ primorial_ne_zero q)
  have md : m ∣ primorial q := Nat.div_dvd_of_dvd dv
  have mf : m < 14 := Nat.lt_succ_of_le small
  by_cases hq : q < 523
  · have test := finiteCuts ⟨q,hq⟩ ⟨m,mf⟩
    simp only [checkCut, sums_eq, log_eval, der_eval, decide_eq_true_eq] at test
    have mk := Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero m0) km.symm
    rw [mk] at test
    apply test (Nat.pos_of_ne_zero m0) md hk
    have D := derivative_mul sf.ne_zero m0
    have L := log_mul sf.ne_zero m0
    rw [km] at D L
    rw [D,L,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact Nat.mul_dvd_mul_left m hd
  · have sq := (squarefree_primorial q).squarefree_of_dvd md
    obtain ⟨p,hp,miss,hit⟩ := blockers ⟨m,mf⟩ (Nat.pos_of_ne_zero m0)
      (Nat.squarefree_iff_prime_squarefree.mp sq 2 Nat.prime_two)
      (Nat.squarefree_iff_prime_squarefree.mp sq 3 Nat.prime_three)
    obtain ⟨pr,le⟩ := blocker_info p hp
    rw [sums_eq, log_eval] at hit
    exact False.elim (omitted_obstruction sf km pr (by omega) miss hit hd)

/-- The first reduction hypothesis holds for every omitted product at most 13. -/
theorem no_small_omitted_multiplier {q m u : ℕ} (qp : q.Prime) (md : m ∣ primorial q)
    (miss : ¬q ∣ m) (large : 2 ≤ u) (small : m ≤ 13) :
    arithmeticDerivative (primorial q) ≠ (primorial q / m) * arithmeticDerivative m +
      m * (u * (primorialLog (primorial q) - primorialLog m)) := by
  intro eq
  let k := primorial q / m
  have km : k*m = primorial q := Nat.div_mul_cancel md
  have nz : k*m ≠ 0 := km.symm ▸ primorial_ne_zero q
  have m0 := right_ne_zero_of_mul nz
  have k0 := left_ne_zero_of_mul nz
  have d : k ∣ primorial q := Nat.div_dvd_of_dvd md
  have qd := qp.dvd_primorial
  rw [← km] at qd
  have qk := (qp.dvd_mul.mp qd).resolve_right miss
  have hk : 1 < k := qp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero k0) qk)
  have sf := (squarefree_primorial q).squarefree_of_dvd d
  have largest (p : ℕ) (hp : p ∈ k.primeFactors) : p ≤ q :=
    (Nat.prime_of_mem_primeFactors hp).dvd_primorial_iff.mp ((Nat.dvd_of_mem_primeFactors hp).trans d)
  have dl := derivative_mul k0 m0
  have ll := log_mul k0 m0
  rw [km] at dl ll
  have sub : primorialLog (primorial q) - primorialLog m = primorialLog k := by omega
  change arithmeticDerivative (primorial q) = k * arithmeticDerivative m + _ at eq
  rw [sub, dl, add_comm] at eq
  have prod : arithmeticDerivative k = u * primorialLog k :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero m0) (Nat.add_left_cancel eq)
  have hd : primorialLog k ∣ arithmeticDerivative k := ⟨u, prod.trans (Nat.mul_comm _ _)⟩
  have orig : primorial q / k = m := Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero k0) km.symm
  have hs := squarefree_small_omissions hk sf largest hd (orig.symm ▸ small)
  have table : ∀ n ∈ ([2,10,15,5005] : List ℕ), smallD n = smallLog n ∧ 0 < smallLog n := by decide +kernel
  have tab := table k hs
  rw [der_eval, log_eval] at tab
  have id : 1 * primorialLog k = u * primorialLog k := by simpa only [one_mul, ← prod] using tab.1.symm
  have := Nat.eq_of_mul_eq_mul_right tab.2 id
  omega

end A400171
