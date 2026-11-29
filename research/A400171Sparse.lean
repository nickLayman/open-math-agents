import A400171Sieve

/-!
# Sparse logarithms of potential counterexamples to OEIS A400171
Each prime contributes at most three admissible next digits. This produces explicit
periodic covers in the logarithm coordinate, uniformly in the size of k.
-/

namespace A400171
open OMA.S_oeis_a400171 Finset

private def digits (a p : ℕ) : Finset ℕ :=
  insert 0 (insert 1 ((range p).filter (fun e => p ∣ a + e * primorial (p-1))))

private theorem digits_card (a p : ℕ) (hp : p.Prime) : (digits a p).card ≤ 3 := by
  have roots : ((range p).filter (fun e => p ∣ a + e * primorial (p-1))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, dx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, dy⟩ := Finset.mem_filter.mp hy
    have congr := (Nat.modEq_zero_iff_dvd.mpr dx).trans (Nat.modEq_zero_iff_dvd.mpr dy).symm
    have cop : p.Coprime (primorial (p-1)) := hp.coprime_iff_not_dvd.mpr (fun d => by
      have := hp.dvd_primorial_iff.mp d
      have := hp.pos
      omega)
    exact (Nat.ModEq.cancel_right_of_coprime cop (Nat.ModEq.add_left_cancel' a congr)).eq_of_lt_of_lt
      (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  unfold digits
  have hi := Finset.card_insert_le 1 ((range p).filter (fun e => p ∣ a + e * primorial (p-1)))
  exact (Finset.card_insert_le _ _).trans (by omega)

/-- Possible prefixes for a term whose quotient is coprime to the term. -/
def prefixes : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => if n.Prime then (prefixes n).biUnion (fun a =>
      (digits a n).image (fun e => a + e*primorial (n-1))) else prefixes n

theorem prefixes_card (n : ℕ) : (prefixes n).card ≤ 3 ^ n.primesBelow.card := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [prefixes, Nat.primesBelow_succ]
    by_cases hp : n.Prime
    · simp only [if_pos hp, Finset.card_insert_of_notMem (Nat.notMem_primesBelow n), pow_succ]
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _a ∈ prefixes n, 3 := Finset.sum_le_sum (fun a _ =>
          Finset.card_image_le.trans (digits_card a n hp))
        _ = (prefixes n).card * 3 := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ ih
    · simpa only [if_neg hp] using ih

theorem prefix_mem {k : ℕ} (hk : 1 < k) (cap : ∀ p : ℕ, p.Prime → ¬p^p ∣ k)
    (hd : primorialLog k ∣ arithmeticDerivative k)
    (hc : k.Coprime (arithmeticDerivative k / primorialLog k)) (n : ℕ) :
    prefixLog k n ∈ prefixes n := by
  induction n with
  | zero => simp [prefixLog, prefixes]
  | succ n ih =>
    let e := k.factorization n
    have add : prefixLog k (n+1) = prefixLog k n + e * primorial (n-1) :=
      Finset.sum_range_succ ..
    rw [prefixes, add]
    by_cases hp : n.Prime
    · rw [if_pos hp]
      apply Finset.mem_biUnion.mpr
      refine ⟨_, ih, Finset.mem_image.mpr ⟨e, ?_, rfl⟩⟩
      by_cases low : e ≤ 1
      · rcases (by omega : e = 0 ∨ e = 1) with he|he <;> simp [digits, he]
      have h0 : k ≠ 0 := by omega
      have he : e < n := lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization h0).mpr (cap n hp))
      have pk := (hp.dvd_iff_one_le_factorization h0).mpr (show 1 ≤ e by omega)
      have hit := (local_digit h0 hp pk hd hc).mpr (show 2 ≤ e by omega)
      rw [add] at hit
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he, hit⟩))
    · have he : e = 0 := Nat.factorization_eq_zero_of_not_prime k hp
      simpa only [if_neg hp, he, zero_mul, add_zero] using ih

private theorem log_mod_primorial (k n : ℕ) :
    primorialLog k ≡ prefixLog k n [MOD primorial (n-1)] := by
  let f := fun q => k.factorization q * primorial (q-1)
  have small : ((k.primeFactors.filter (· < n)).sum f) = prefixLog k n := by
    apply Finset.sum_subset
    · intro p h
      exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    · intro p hm hn
      have no : p ∉ k.primeFactors := fun h => hn (Finset.mem_filter.mpr ⟨h, Finset.mem_range.mp hm⟩)
      have hz : k.factorization p = 0 := by
        by_contra! h
        exact no (Finsupp.mem_support_iff.mpr h)
      simp [hz]
  have rem : primorial (n-1) ∣ ((k.primeFactors.filter (fun q => ¬q < n)).sum f) := by
    apply Finset.dvd_sum
    intro q hq
    have h := (Finset.mem_filter.mp hq).2
    exact dvd_mul_of_dvd_right (primorial_dvd_primorial (by omega : n-1 ≤ q-1)) _
  change k.primeFactors.sum f ≡ _ [MOD _]
  rw [← Finset.sum_filter_add_sum_filter_not k.primeFactors (· < n), small]
  simpa using (Nat.modEq_zero_iff_dvd.mpr rem).add_left (prefixLog k n)

private theorem radix_step {n : ℕ} (hn : 0 < n) :
    primorial n = if n.Prime then primorial (n-1) * n else primorial (n-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.add_one_sub_one]
  rw [primorial_eq_prod_primesLE, Nat.primesLE_succ, primorial_eq_prod_primesLE]
  by_cases hp : (n+1).Prime
  · have hn : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
    simp only [if_pos hp, Finset.prod_insert hn, Nat.mul_comm (n+1)]
  · simp only [if_neg hp]

private theorem three_pow_le {n : ℕ} (hn : 8 ≤ n) : 3^n.primesBelow.card ≤ primorial (n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.primesBelow_succ, Nat.add_one_sub_one, radix_step (by omega : 0 < n)]
    by_cases hp : n.Prime
    · simp only [if_pos hp, Finset.card_insert_of_notMem (Nat.notMem_primesBelow n), pow_succ]
      exact Nat.mul_le_mul ih (by omega)
    · simpa only [if_neg hp] using ih

/-- For any prescribed denominator, logarithms of all eligible terms with
coprime quotient lie in fewer than that fraction of residues modulo a primorial. -/
theorem sparse_cover (b : ℕ) : ∃ m : ℕ, 0 < m ∧ ∃ s : Finset ℕ, b*s.card < m ∧
    ∀ k : ℕ, 1 < k → (∀ p : ℕ, p.Prime → ¬p^p ∣ k) → primorialLog k ∣ arithmeticDerivative k →
      k.Coprime (arithmeticDerivative k / primorialLog k) → primorialLog k % m ∈ s := by
  obtain ⟨p, large, hp⟩ := Nat.exists_infinite_primes (3*b+8)
  let m := primorial p
  let s := (prefixes (p+1)).image (· % m)
  refine ⟨m, primorial_pos _, s, ?_, ?_⟩
  · have card : s.card ≤ 3^p.primesBelow.card * 3 := by
      have h : s.card ≤ 3^(p+1).primesBelow.card := Finset.card_image_le.trans (prefixes_card (p+1))
      simpa [s, Nat.primesBelow_succ, hp, Nat.notMem_primesBelow, pow_succ] using
        (h : s.card ≤ _)
    calc
      b*s.card ≤ b*(3^p.primesBelow.card * 3) := Nat.mul_le_mul_left b card
      _ = 3^p.primesBelow.card * (3*b) := by ac_rfl
      _ < 3^p.primesBelow.card * p := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ ≤ primorial (p-1)*p := Nat.mul_le_mul_right _ (three_pow_le (by omega))
      _ = m := by simp [m, radix_step hp.pos, hp]
  · intro k hk cap hd hc
    have h := log_mod_primorial k (p+1)
    simp only [Nat.add_one_sub_one] at h
    exact Finset.mem_image.mpr ⟨_, prefix_mem hk cap hd hc _, h.symm⟩

def CounterexampleLog (z : ℕ) : Prop :=
  ∃ k : ℕ, 1 < k ∧ (∀ p : ℕ, p.Prime → ¬p^p ∣ k) ∧
    primorialLog k ∣ arithmeticDerivative k ∧
    ¬(arithmeticDerivative k / primorialLog k = 1 ↔ Squarefree k) ∧ primorialLog k = z

noncomputable def counterexampleLogsBelow (N : ℕ) : Finset ℕ := by
  classical exact (range N).filter CounterexampleLog

/-- The logarithms of counterexamples, if any exist, have natural density zero.
The inequality states the limit without division or a choice of real-valued density. -/
theorem counterexample_logs_density_zero (b : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, b * (counterexampleLogsBelow N).card ≤ N := by
  classical
  obtain ⟨m, hm, s, small, cover⟩ := sparse_cover (2*b)
  refine ⟨m, fun N hN => ?_⟩
  have card : (counterexampleLogsBelow N).card ≤ s.card * (N/m+1) := by
    rw [← Finset.card_range (N/m+1), ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun z => (z%m,z/m))
    · intro z hz
      obtain ⟨lt, k,hk,cap,hd,bad,rfl⟩ := Finset.mem_filter.mp hz
      have co : k.Coprime (arithmeticDerivative k / primorialLog k) := by
        by_contra hc
        exact bad ⟨fun h => (hc (h ▸ Nat.coprime_one_right _)).elim,
          fun sf => (hc (squarefree_coprime_quotient sf hd)).elim⟩
      exact Finset.mem_product.mpr ⟨cover k hk cap hd co,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp lt).le))⟩
    · intro x _ y _ h
      have hr : x%m = y%m := congrArg Prod.fst h
      have hq : x/m = y/m := congrArg Prod.snd h
      calc
        x = x%m + m*(x/m) := (Nat.mod_add_div x m).symm
        _ = y%m + m*(y/m) := by rw [hr,hq]
        _ = y := Nat.mod_add_div y m
  have pos : 0 < N/m := Nat.div_pos hN hm
  calc
    b*(counterexampleLogsBelow N).card ≤ b*(s.card*(N/m+1)) := Nat.mul_le_mul_left _ card
    _ ≤ b*(s.card*(2*(N/m))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = (2*b*s.card)*(N/m) := by ac_rfl
    _ ≤ m*(N/m) := Nat.mul_le_mul_right _ small.le
    _ ≤ N := Nat.mul_div_le _ _

end A400171
