import research.KotzigDegrees

/-! # Independent disjoint blocks with unequal coordinate probabilities -/
namespace KotzigWeightedBlocks
open Finset KotzigReservoir KotzigCoupling KotzigDegrees
variable {A I : Type*} [Fintype A] [DecidableEq A] [DecidableEq I]

theorem transform (p : A → ℝ) (z : ℝ) (s : Finset I) (block : I → Finset A)
    (sep : (s : Set I).PairwiseDisjoint block) :
    (∑ w : A → Bool, weight p w * z^((s.filter (fun i => block i ⊆ bitSet w)).card)) =
      ∏ i ∈ s, (1+(z-1)*(∏ a ∈ block i, p a)) := by
  classical
  let h (w : A → Bool) (i : I) : ℝ := if block i ⊆ bitSet w then z-1 else 0
  have expand (w) : z^((s.filter (fun i => block i ⊆ bitSet w)).card) =
      ∑ t ∈ s.powerset, ∏ i ∈ t, h w i := by
    rw [← prod_one_add]
    calc
      _ = ∏ i ∈ s, (if block i ⊆ bitSet w then z else 1) := by rw [prod_ite]; simp
      _ = _ := by
        apply prod_congr rfl
        intro i _
        by_cases e : block i ⊆ bitSet w <;> simp [h,e]
  have term (t : Finset I) (w) : (∏ i ∈ t, h w i) =
      if t.biUnion block ⊆ bitSet w then (z-1)^t.card else 0 := by
    by_cases he : t.biUnion block ⊆ bitSet w
    · rw [if_pos he,← prod_const]
      apply prod_congr rfl
      intro i hi
      exact if_pos (fun _ hm => he (mem_biUnion.mpr ⟨i,hi,hm⟩))
    · rw [if_neg he]
      obtain ⟨a,ha,hn⟩ := Finset.not_subset.mp he
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
      exact prod_eq_zero hi (if_neg (fun hb => hn (hb ha)))
  simp_rw [expand,mul_sum]
  rw [sum_comm,prod_one_add]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_powerset.mp ht
  have dis : (t : Set I).PairwiseDisjoint block := fun _ hi _ hj ne => sep (ht' hi) (ht' hj) ne
  calc
    _ = ∑ w : A → Bool, (if t.biUnion block ⊆ bitSet w then weight p w else 0)*(z-1)^t.card := by
      apply sum_congr rfl
      intro w _
      rw [term]
      split <;> simp
    _ = (z-1)^t.card * (∏ a ∈ t.biUnion block, p a) := by rw [← sum_mul,cylinder,mul_comm]
    _ = _ := by rw [prod_biUnion dis,prod_mul_distrib,prod_const]

theorem tail (p : A → ℝ) (p0 : ∀ a, 0 ≤ p a) (p1 : ∀ a, p a ≤ 1)
    (s : Finset I) (block : I → Finset A) (sep : (s : Set I).PairwiseDisjoint block)
    (q : ℝ) (lower : ∀ i ∈ s, q ≤ ∏ a ∈ block i, p a) (k : ℕ) :
    mass p (fun w => (s.filter (fun i => block i ⊆ bitSet w)).card ≤ k) ≤
      2^k*(1-q/2)^s.card := by
  classical
  let count w := (s.filter (fun i => block i ⊆ bitSet w)).card
  have gen := transform p (1/2) s block sep
  have h : mass p (fun w => count w ≤ k)*(1/2:ℝ)^k ≤
      ∑ w : A → Bool, weight p w*(1/2:ℝ)^(count w) := by
    unfold mass
    rw [sum_mul]
    apply sum_le_sum
    intro w _
    by_cases low : count w ≤ k
    · rw [if_pos low]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) low)
        (weight_nonneg p p0 p1 w)
    · rw [if_neg low,zero_mul]
      exact mul_nonneg (weight_nonneg p p0 p1 w) (by positivity)
  have bound : (∏ i ∈ s, (1+((1:ℝ)/2-1)*(∏ a ∈ block i, p a))) ≤ (1-q/2)^s.card := by
    rw [← prod_const]
    apply prod_le_prod
    · intro i _
      have upper : (∏ a ∈ block i, p a) ≤ 1 := prod_le_one (fun a _ => p0 a) (fun a _ => p1 a)
      linarith
    · intro i hi
      have low := lower i hi
      linarith
  rw [show (∑ w : A → Bool, weight p w*(1/2:ℝ)^(count w)) = _ from gen] at h
  have result := mul_le_mul_of_nonneg_left (h.trans bound) (show 0 ≤ (2:ℝ)^k by positivity)
  rw [mul_left_comm] at result
  simpa [count,one_div] using result

theorem exponential (q : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) (k m : ℕ)
    (room : (k:ℝ) ≤ q*m/4) :
    (2:ℝ)^k*(1-q/2)^m ≤ Real.exp (-q*m/4) := by
  have first : (2:ℝ)^k ≤ Real.exp (k:ℝ) := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
      (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]) k
    simpa [← Real.exp_nat_mul] using h
  have second : (1-q/2)^m ≤ Real.exp (-(q*m/2)) := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1-q/2 by linarith)
      (show 1-q/2 ≤ Real.exp (-q/2) by linarith [Real.add_one_le_exp (-q/2)]) m
    rw [← Real.exp_nat_mul] at h
    convert h using 1 <;> congr 1 <;> ring
  calc
    _ ≤ Real.exp (k:ℝ)*Real.exp (-(q*m/2)) :=
      mul_le_mul first second (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    _ = Real.exp ((k:ℝ)-q*m/2) := by rw [← Real.exp_add,sub_eq_add_neg]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem avoid {V : Type*} [DecidableEq V] (s : Finset I) (block : I → Finset V)
    (sep : (s : Set I).PairwiseDisjoint block) (B : Finset V) (room : B.card < s.card) :
    ∃ i ∈ s, Disjoint (block i) B := by
  classical
  by_contra! fail
  have pos (i) (hi : i ∈ s) : 1 ≤ (block i ∩ B).card := by
    obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp (fail i hi)
    exact card_pos.mpr ⟨a,mem_inter.mpr ⟨ha,hb⟩⟩
  have dis : (s : Set I).PairwiseDisjoint (fun i => block i ∩ B) :=
    fun _ hi _ hj ne => (sep hi hj ne).mono inter_subset_left inter_subset_left
  have cap : s.card ≤ B.card := calc
    _ = ∑ _i ∈ s, (1:ℕ) := by simp
    _ ≤ ∑ i ∈ s, (block i ∩ B).card := sum_le_sum pos
    _ = (s.biUnion (fun i => block i ∩ B)).card := (card_biUnion dis).symm
    _ ≤ B.card := card_le_card (by
      intro a ha
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      exact (mem_inter.mp hi).2)
  exact (not_le_of_gt room) cap

end KotzigWeightedBlocks
