import research.KotzigCorrelationTail
import research.KotzigThresholdTails
import research.KotzigConditionalRepletion

/-! # Every colour has many edges inside one random vertex set -/
namespace KotzigRandomRepleteSet
open Finset Filter Topology KotzigReservoir KotzigRandomSwitcher KotzigCyclicPrescribed
  KotzigFinishingLaw KotzigCoupling KotzigShiftEnergy KotzigCorrelationTail
  KotzigBoundedDifferences KotzigConditionalRepletion KotzigThreshold KotzigLeaf

theorem product_mean {J : Type*} [Fintype J] [DecidableEq J] {m : ℕ}
    (l r : J → Fin m) (ne : ∀ j, l j ≠ r j) (p : ℝ) :
    mean p (score l r 0)=Fintype.card J*p^2 := by
  classical
  have one (j : J) : (∑ w : Fin m → Bool,
      bitMass p w*(centred 0 (w (l j))*centred 0 (w (r j))))=p^2 := by
    calc
      _ = ∑ w : Fin m → Bool, if {l j,r j} ⊆ bitSet w then bitMass p w else 0 := by
        apply sum_congr rfl
        intro w _
        cases hl : w (l j) <;> cases hr : w (r j) <;>
          simp [centred,insert_subset_iff,singleton_subset_iff,bitSet,hl,hr]
      _ = _ := by simpa [ne j] using bit_cylinders (A:=Fin m) p {l j,r j}
  unfold mean score
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [one]
  simp

theorem edge_lower {n : ℕ} (hn : 0 < n) (w : Host n → Bool) (d : Fin n) :
    score id (fun x : Host n => x+step d) 0 w ≤
      ((edges (nd n hn) (bitSet w) (bitSet w) d).card:ℝ) := by
  classical
  let S := univ.filter (fun x : Host n => w x=true ∧ w (x+step d)=true)
  have sn : step d ≠ 0 := by intro h; have := congrArg Fin.val h; simp [step] at this
  have ne (x : Host n) : x ≠ x+step d := by
    intro h
    exact sn (add_left_cancel ((add_zero x).trans h)).symm
  have count : S.card ≤ (edges (nd n hn) (bitSet w) (bitSet w) d).card := by
    apply card_le_card_of_injOn (fun x => (x,x+step d))
    · intro x hx
      have hw := (mem_filter.mp hx).2
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw.1⟩,
        mem_filter.mpr ⟨mem_univ _,hw.2⟩⟩,ne x,?_⟩
      exact (nd_eq_iff hn (ne x) d).mpr (by simp [endpoints])
    · intro x _ y _ eq
      exact congrArg Prod.fst eq
  have value : score id (fun x : Host n => x+step d) 0 w=(S.card:ℝ) := by
    have term (x : Host n) : centred 0 (w x)*centred 0 (w (x+step d)) =
        if w x=true ∧ w (x+step d)=true then (1:ℝ) else 0 := by
      cases h : w x <;> cases h' : w (x+step d) <;> simp [centred,h,h']
    simp only [score,id_eq,term]
    simp [S]
  rw [value]
  exact_mod_cast count

theorem colour_failure {n : ℕ} (hn : 0 < n) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (d : Fin n) :
    prob (bitMass p) (fun w => ((edges (nd n hn) (bitSet w) (bitSet w) d).card:ℝ) < p^2*n) ≤
      2*Real.exp (-p^4*n/192) := by
  classical
  have sn : step d ≠ 0 := by intro h; have := congrArg Fin.val h; simp [step] at this
  have ne (x : Host n) : x ≠ x+step d := by
    intro h
    exact sn (add_left_cancel ((add_zero x).trans h)).symm
  have load (i : Host n) : (univ.filter (fun x : Host n => x=i ∨ x+step d=i)).card ≤ 2 := by
    apply (card_le_card (show univ.filter (fun x : Host n => x=i ∨ x+step d=i) ⊆ {i,i-step d} from ?_)).trans
      (by simpa using card_insert_le i {i-step d})
    intro x hx
    rcases (mem_filter.mp hx).2 with h|h
    · simp [h]
    · simp [eq_sub_iff_add_eq.mpr h]
  let f := score id (fun x : Host n => x+step d) 0
  have expectation : mean p f=(2*(n:ℝ)+1)*p^2 := by
    simpa [f,Host] using product_mean id (fun x : Host n => x+step d) ne p
  have pp : p^2 ≤ 1 := pow_le_one₀ p0 p1
  have tail := KotzigBoundedDifferences.tail p 4 (p^2/96) (p^2*n) p0 p1 (by norm_num)
    (by positivity) (by nlinarith only [pp]) f
    (by convert lipschitz id (fun x : Host n => x+step d) 2 load 0 (by norm_num) (by norm_num) using 1 <;> norm_num)
  apply le_trans (prob_mono _ (fun w => bitMass_nonneg p0 p1 w) ?_) (tail.trans ?_)
  · intro w bad
    rw [expectation]
    have bound := (edge_lower hn w d).trans_lt bad
    change f w < p^2*n at bound
    exact le_abs.mpr (.inr (by nlinarith only [bound,sq_nonneg p]))
  · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    change (2*(n:ℝ)+1)*(p^2/96*4)^2-p^2/96*(p^2*n) ≤ -p^4*n/192
    nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (pow_nonneg p0 4)]

theorem failure {n : ℕ} (hn : 0 < n) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    prob (bitMass p) (fun w => ¬Replete hn (bitSet w) (bitSet w) (p^2*n)) ≤
      2*n*Real.exp (-p^4*n/192) := by
  classical
  let bad (d : Fin n) (w : Host n → Bool) :=
    ((edges (nd n hn) (bitSet w) (bitSet w) d).card:ℝ) < p^2*n
  have bound := union_bound univ (bitMass p) (fun w _ => bitMass_nonneg p0 p1 w) univ bad
    (2*Real.exp (-p^4*n/192)) (fun d _ => colour_failure hn p p0 p1 d)
  simpa [prob,Replete,bad,not_forall,not_le,mul_assoc,mul_left_comm,mul_comm] using bound

theorem law_failure {n : ℕ} (hn : 0 < n) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (X : Ω → Host n → Bool)
    (law : HasLaw ρ X (fun _ => p)) :
    prob ρ (fun ω => ¬Replete hn (bitSet (X ω)) (bitSet (X ω)) (p^2*n)) ≤
      2*n*Real.exp (-p^4*n/192) := by
  rw [law (fun w => ¬Replete hn (bitSet w) (bitSet w) (p^2*n))]
  simpa only [mass,prob,weight,bitMass] using failure hn p p0 p1

noncomputable def envelope (A n : ℕ) : ℝ :=
  2*n*Real.exp (-(n:ℝ)/(192*(scale n:ℝ)^(4*A)))

theorem envelope_decay (A L : ℕ) :
    Tendsto (fun n : ℕ => (scale n:ℝ)^L*envelope A n) atTop (𝓝 0) := by
  have lim := (KotzigThresholdTails.concentration (4*A) 1 L (1/192) (by norm_num)).const_mul 2
  simp only [mul_zero] at lim
  apply lim.congr
  intro n
  unfold envelope
  simp only [pow_one]
  have ex : -(n:ℝ)/(192*(scale n:ℝ)^(4*A)) =
      -(1/192:ℝ)*n/(scale n:ℝ)^(4*A) := by ring
  rw [ex]
  ring

theorem envelope_bound (A n : ℕ) (p : ℝ) (lower : 1/(scale n:ℝ)^A ≤ p) :
    2*n*Real.exp (-p^4*n/192) ≤ envelope A n := by
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have bound : 1/(scale n:ℝ)^(4*A) ≤ p^4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(scale n:ℝ)^A) lower 4
    simpa only [div_pow,one_pow,← pow_mul,Nat.mul_comm A 4] using h
  unfold envelope
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  calc
    _ ≤ -(1/(scale n:ℝ)^(4*A))*(n:ℝ)/192 := by
      have h := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) n)
      linarith only [h]
    _ = _ := by ring

theorem whp (A : ℕ) (ε : ℝ) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ p : ℝ,
      1/(scale n:ℝ)^A ≤ p → p ≤ 1 → ∀ {Ω : Type*} [Fintype Ω]
      (ρ : Ω → ℝ) (X : Ω → Host n → Bool), HasLaw ρ X (fun _ => p) →
      prob ρ (fun ω => ¬Replete hn (bitSet (X ω)) (bitSet (X ω)) (p^2*n)) < ε := by
  have lim : Tendsto (envelope A) atTop (𝓝 0) := by simpa using envelope_decay A 0
  filter_upwards [lim.eventually_lt_const ε0] with n small
  intro hn p lower p1 Ω _ ρ X law
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have p0 : 0 ≤ p := (by positivity : 0 ≤ 1/(scale n:ℝ)^A).trans lower
  exact (law_failure hn p p0 p1 ρ X law).trans_lt ((envelope_bound A n p lower).trans_lt small)

end KotzigRandomRepleteSet
