import research.KotzigSmallCoverReservoirs
import research.KotzigCategoricalReservoir
import research.KotzigThresholdTails
import research.KotzigThresholdFractions

/-! # Uniform small-colour covering inside a joint random reservoir -/
namespace KotzigSmallCoverUniform
open Finset Filter Topology KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigCyclicPrescribed KotzigRainbowPathFamily KotzigCategoricalReservoir KotzigThreshold

def Coverable {n : ℕ} (hn : 0 < n) (m r s : ℕ) (w : Fin n ⊕ Host n → Bool) : Prop :=
  ∀ S : Finset (Fin n), Disjoint S (rainbowPool w) → S.card ≤ s →
    ∀ ends : (Fin m × Fin 2) ↪ Host n,
      ∃ F : Family (KotzigRandomSwitcher.nd n hn) (fun i => ends (i,0)) (fun i => ends (i,1))
        (bitSet (fun x => w (.inr x))) (4*r+3), S ⊆ F.palette ∧ F.palette ⊆ S ∪ rainbowPool w

noncomputable def error (β : ℝ) (n : ℕ) : ℝ :=
  2*n*Real.exp (-(β/2)^4*n/192)+Real.exp (-(β/2)*n/4)+
    (2*n+1)^2*Real.exp (1-(β/2)^5*n/64)

theorem decay (β : ℝ) (β0 : 0 < β) : Tendsto (error β) atTop (𝓝 0) := by
  have a := (KotzigThresholdTails.concentration 0 1 0 ((β/2)^4/192) (by positivity)).const_mul 2
  have b := KotzigThresholdTails.concentration 0 0 0 ((β/2)/4) (by positivity)
  have lower : ∀ᶠ n : ℕ in atTop, 1/(scale n:ℝ) ≤ β/2 := by
    simpa using (KotzigThresholdFractions.inverse_power 1 (by decide) 1).eventually_le_const
      (by positivity : (0:ℝ) < β/2)
  have c := KotzigShortPathProbability.density_decay 1 (fun _ => β/2) (by simpa using lower)
  have lim := (a.add b).add c
  simp only [mul_zero,add_zero] at lim
  apply lim.congr
  intro n
  simp only [error,KotzigShortPathProbability.error,pow_zero,pow_one,mul_one,one_mul,div_one]
  have e₁ : -((β/2)^4/192)*(n:ℝ)=-(β/2)^4*n/192 := by ring
  have e₂ : -((β/2)/4)*(n:ℝ)=-(β/2)*n/4 := by ring
  rw [e₁,e₂]
  ring

theorem whp (β : ℝ) (β0 : 0 < β) (β1 : β ≤ 1) (ε : ℝ) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ m r s : ℕ,
    s ≤ m*r → (m*r:ℕ) ≤ (β/2)*(n:ℝ)/4 →
    (8*m*(r+1):ℕ) < (β/2)^2*(n:ℝ) →
    (7*m*(r+1):ℕ) ≤ (β/2)^5*(n:ℝ)/128 →
    ∀ {Ω : Type*} [Fintype Ω], ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
    ∀ w : Ω → Fin n ⊕ Host n → Bool, HasLaw ρ w (rates β β) →
    prob ρ (fun ω => ¬Coverable hn m r s (w ω)) < ε := by
  filter_upwards [(decay β β0).eventually_lt_const ε0,eventually_ge_atTop 16] with n small large
  intro hn m r s count capacity rich budget Ω _ ρ nn w law
  classical
  have half0 : 0 ≤ β/2 := by positivity
  have half1 : β/2 ≤ 1 := by linarith
  obtain ⟨θ,F,pos,keep,fl,fs,fd⟩ := split ρ nn w (rates β β)
    (fun _ : Fin 2 => rates (β/2) (β/2)) (fun i => by cases i <;> exact β1)
    (fun _ i => by cases i <;> exact half0)
    (fun i => by cases i <;> simp [rates,Fin.sum_univ_succ] <;> linarith) law
  have failure := KotzigSmallCoverReservoirs.failure hn large (β/2) (β/2) (β/2) (β/2) (β/2)
    half0 half1 half0 half1 half0 le_rfl le_rfl half1 half1 (7*m*(r+1)) budget
    θ pos (F 0) (F 1) (fl 0) (fl 1)
  have good : ∀ z, KotzigSmallCoverReservoirs.Good hn (F 0 z) (F 1 z) (β/2) (β/2) (7*m*(r+1)) →
      Coverable hn m r s (w z.1) := by
    intro z ok S dis size ends
    have vertices (i : Fin 2) : bitSet (fun x => F i z (.inr x)) ⊆ bitSet (fun x => w z.1 (.inr x)) := by
      intro x hx
      have h := fs i z (show Sum.inr x ∈ bitSet (F i z) by simpa [bitSet] using hx)
      simpa [bitSet] using h
    have colours (i : Fin 2) : rainbowPool (F i z) ⊆ rainbowPool (w z.1) := by
      intro d hd
      have h := fs i z (show Sum.inl d ∈ bitSet (F i z) by simpa [rainbowPool,bitSet] using hd)
      simpa [rainbowPool,bitSet] using h
    have apart : Disjoint (rainbowPool (F 0 z)) (rainbowPool (F 1 z)) := by
      apply disjoint_left.mpr
      intro d h₀ h₁
      exact disjoint_left.mp (fd z (by decide : (0:Fin 2) ≠ 1))
        (show Sum.inl d ∈ bitSet (F 0 z) by simpa [rainbowPool,bitSet] using h₀)
        (show Sum.inl d ∈ bitSet (F 1 z) by simpa [rainbowPool,bitSet] using h₁)
    exact KotzigSmallCoverReservoirs.cover hn (F 0 z) (F 1 z) (β/2) (β/2) ok _ _ S
      (vertices 0) (vertices 1) (colours 0) (colours 1) apart dis ends (size.trans count)
      capacity rich le_rfl
  apply lt_of_le_of_lt _ small
  apply le_trans _ failure
  rw [← keep]
  apply prob_mono θ pos
  intro z bad ok
  exact bad (good z ok)

end KotzigSmallCoverUniform
