import research.KotzigAlmostCoverProbability
import research.KotzigCategoricalReservoir

/-! # Selecting disjoint almost-cover reservoirs inside the unused pools
The two parent pools need only their individual laws. The connector field
is carried through the extension with its full joint law unchanged.
-/
namespace KotzigAlmostCoverSplit
open Finset Filter Topology KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigCategoricalReservoir KotzigCyclicPrescribed KotzigAlmostCoverReservoirs KotzigThreshold

abbrev Space (Ω : Type*) (n l : ℕ) :=
  (Ω × Labels (Host n) (Option (Fin l))) × Labels (Fin n) (Fin l × Fin 2)
def original {Ω : Type*} {n l : ℕ} (z : Space Ω n l) : Ω := z.1.1
noncomputable def vertexRate {l : ℕ} (p r : ℝ) : Option (Fin l) → ℝ
  | none => p
  | some _ => r/2

theorem split {n l : ℕ} {Ω : Type*} [Fintype Ω]
    (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω) (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool)
    (a d p r : ℝ) (a1 : a ≤ 1) (d1 : d ≤ 1) (p0 : 0 ≤ p) (r0 : 0 ≤ r)
    (vb : p+l*(r/2) ≤ a) (cb : (2*l)*r ≤ d)
    (vl : HasLaw ρ V (fun _ => a)) (dl : HasLaw ρ D (fun _ => d)) :
    ∃ (θ : Space Ω n l → ℝ) (F : Option (Fin l) → Space Ω n l → Host n → Bool)
      (C : (Fin l × Fin 2) → Space Ω n l → Fin n → Bool),
      (∀ z, 0 ≤ θ z) ∧ (∀ E, prob θ (fun z => E (original z))=prob ρ E) ∧
      (∀ j, HasLaw θ (F j) (fun _ => vertexRate p r j)) ∧
      (∀ i, HasLaw θ (C i) (fun _ => r)) ∧
      (∀ j z, bitSet (F j z) ⊆ bitSet (V (original z))) ∧
      (∀ i z, bitSet (C i z) ⊆ bitSet (D (original z))) ∧
      (∀ z, Pairwise (fun i j => Disjoint (bitSet (F i z)) (bitSet (F j z)))) ∧
      (∀ z, Pairwise (fun i j => Disjoint (bitSet (C i z)) (bitSet (C j z)))) := by
  classical
  obtain ⟨τ,F,pos,keep,fl,fs,fd⟩ := KotzigCategoricalReservoir.split ρ nn V (fun _ => a)
    (fun j : Option (Fin l) => fun _ => vertexRate p r j) (fun _ => a1)
    (fun j _ => by
      cases j with
      | none => exact p0
      | some _ => exact div_nonneg r0 (by norm_num))
    (fun _ => by simpa [vertexRate,Fintype.sum_option] using vb) vl
  obtain ⟨θ,C,pos',keep',cl,cs,cd⟩ := KotzigCategoricalReservoir.split τ pos
    (fun z => D z.1) (fun _ => d) (fun _ : Fin l × Fin 2 => fun _ => r) (fun _ => d1)
    (fun _ _ => r0) (fun _ => by simpa [mul_comm,mul_assoc] using cb)
    (fun E => (keep _).trans (dl E))
  exact ⟨θ,fun j z => F j z.1,C,pos',fun E => (keep' _).trans (keep E),
    fun j E => (keep' _).trans (fl j E),cl,fun j z => fs j z.1,cs,fun z => fd z.1,cd⟩

def Ready {n l : ℕ} (hn : 0 < n) (V : Finset (Host n)) (D : Finset (Fin n))
    (w : Fin n ⊕ Host n → Bool) (p R : ℝ) (q δ b : ℕ) : Prop :=
  ∃ (X : Host n → Bool) (W : Fin l → Host n → Bool) (C : Fin l × Fin 2 → Fin n → Bool),
    bitSet X ⊆ V ∧ (∀ j, bitSet (W j) ⊆ V) ∧ (∀ i, bitSet (C i) ⊆ D) ∧
    (∀ j, Disjoint (bitSet X) (bitSet (W j))) ∧
    Pairwise (fun i j => Disjoint (bitSet (W i)) (bitSet (W j))) ∧
    Pairwise (fun i j => Disjoint (bitSet (C i)) (bitSet (C j))) ∧ Good hn X W C w p R q δ b

/-- Failure of existence on the original space is bounded by failure for
the chosen disjoint pieces on the extended space. -/
theorem transfer {n l : ℕ} (hn : 0 < n) {Ω : Type*} [Fintype Ω]
    (ρ : Ω → ℝ) (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool)
    (w : Ω → Fin n ⊕ Host n → Bool) (p R : ℝ) (q δ b : ℕ)
    (θ : Space Ω n l → ℝ) (nn : ∀ z, 0 ≤ θ z)
    (F : Option (Fin l) → Space Ω n l → Host n → Bool)
    (C : (Fin l × Fin 2) → Space Ω n l → Fin n → Bool)
    (keep : ∀ E, prob θ (fun z => E (original z))=prob ρ E)
    (fs : ∀ j z, bitSet (F j z) ⊆ bitSet (V (original z)))
    (cs : ∀ i z, bitSet (C i z) ⊆ bitSet (D (original z)))
    (fd : ∀ z, Pairwise (fun i j => Disjoint (bitSet (F i z)) (bitSet (F j z))))
    (cd : ∀ z, Pairwise (fun i j => Disjoint (bitSet (C i z)) (bitSet (C j z)))) :
    prob ρ (fun ω => ¬Ready (l:=l) hn (bitSet (V ω)) (bitSet (D ω)) (w ω) p R q δ b) ≤
      prob θ (fun z => ¬Good hn (F none z) (fun j => F (some j) z) (fun i => C i z)
        (w (original z)) p R q δ b) := by
  rw [← keep]
  apply prob_mono θ nn
  intro z bad good
  exact bad ⟨F none z,fun j => F (some j) z,fun i => C i z,fs none z,
    fun j => fs (some j) z,fun i => cs i z,
    fun j => fd z (by simp : (none : Option (Fin l)) ≠ some j),
    fun i j ne => fd z (fun e => ne (Option.some.inj e)),cd z,good⟩

theorem whp (A B P S T L : ℕ) (ε : ℝ) (ε0 : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ hn : 0 < n, ∀ a d r β p c v s t : ℝ,
    a ≤ 1 → d ≤ 1 → 1/(scale n:ℝ)^A ≤ r → r ≤ 1/2 → 1/(scale n:ℝ)^B ≤ β → β ≤ 1 →
    1/(scale n:ℝ)^P ≤ p → p ≤ 1 → 1/(scale n:ℝ)^S ≤ s →
    s ≤ c → s ≤ v → c ≤ 1 → v ≤ 1 → 1/(scale n:ℝ)^T ≤ t → t ≤ 1 →
    ∀ l b : ℕ, l ≤ (scale n)^L → (b:ℝ) ≤ s^5*n/128 →
    p+l*(r/2) ≤ a → (2*l)*r ≤ d →
    ∀ {Ω : Type*} [Fintype Ω], ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
    ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (w : Ω → Fin n ⊕ Host n → Bool),
    HasLaw ρ V (fun _ => a) → HasLaw ρ D (fun _ => d) → HasLaw ρ w (rates c v) →
    prob ρ (fun ω => ¬Ready (l:=l) hn (bitSet (V ω)) (bitSet (D ω)) (w ω)
      p (((2*l*r+c)+2*t*(2*l+1))*n) ⌊r*n⌋₊ ⌊β*n⌋₊ b) < ε := by
  filter_upwards [KotzigAlmostCoverProbability.whp A B P S T L ε ε0] with n good
  intro hn a d r β p c v s t a1 d1 rl ru bl bu pl p1 sl sc sv c1 v1 tl t1 l b layers budget vb cb Ω _ ρ nn V D w vl dl wl
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have p0 : 0 ≤ p := (by positivity : 0 ≤ 1/(scale n:ℝ)^P).trans pl
  have r0 : 0 ≤ r := (by positivity : 0 ≤ 1/(scale n:ℝ)^A).trans rl
  obtain ⟨θ,F,C,pos,keep,fl,cl,fs,cs,fd,cd⟩ := split ρ nn V D a d p r a1 d1 p0 r0 vb cb vl dl
  have bound := good hn r β p c v s t rl ru bl bu pl p1 sl sc sv c1 v1 tl t1 l b layers budget
    θ pos (F none) (fun j => F (some j)) C (fun z => w (original z))
    (fl none) (fun j => fl (some j)) cl (fun E => (keep _).trans (wl E))
  exact (transfer hn ρ V D w p _ _ _ b θ pos F C keep fs cs fd cd).trans_lt bound

end KotzigAlmostCoverSplit
