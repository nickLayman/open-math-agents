import research.KotzigAlmostCoverScales
import research.KotzigAlmostCoverUniform

/-! # Almost-cover probability with the chosen rounded parameters
All numerical gates are discharged uniformly in the admissible path length
and in the first-stage count between the stated coverage bounds.
-/
namespace KotzigAlmostCoverChosen
open Finset Filter Topology KotzigThreshold KotzigThresholdFractions KotzigReservoir
  KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed KotzigAlmostCoverBudget

theorem whp (C : ℕ) (C4 : 4 ≤ C) (p ξ : ℝ) (p0 : 0 < p) (p1 : p ≤ 1/2)
    (ξ0 : 0 < ξ) (ξsmall : ξ ≤ (1/(C:ℝ))/1000) (coverage : 1/(C:ℝ) ≤ p^2/4)
    (e : ℝ) (e0 : 0 < e) : ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
    ∀ m k : ℕ, 0 < k → k ≤ Nat.sqrt (scale n) → Nat.sqrt (scale n) < k+16680 →
    k%12=7 → m ≤ n/(C*k) → (1/(2*(C:ℝ)))*n ≤ ((m*k:ℕ):ℝ) →
    ∀ {Ω : Type*} [Fintype Ω], ∀ (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
    ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (w : Ω → Fin n ⊕ Host n → Bool),
    HasLaw ρ V (fun _ => 2*p) → HasLaw ρ D (fun _ => 3*(1/(C:ℝ))/4) →
    HasLaw ρ w (rates (ξ/16) (ξ/16)) →
    (∀ ω, Disjoint (bitSet (V ω)) (bitSet (fun x => w ω (.inr x)))) →
    (∀ ω, Disjoint (bitSet (D ω)) (rainbowPool (w ω))) →
    prob ρ (fun ω => ¬KotzigAlmostCoverUniform.Coverable hn m ⌊ξ*n⌋₊ ((k-7)/3)
      (bitSet (V ω)) (bitSet (D ω)) (w ω)) < e := by
  have C0 : 0 < C := by omega
  have cr : (0:ℝ) < C := by exact_mod_cast C0
  have inv : 1/(C:ℝ) ≤ 1 := by
    apply (div_le_iff₀ cr).mpr
    have h : (1:ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
    simpa using h
  have ξ1 : ξ ≤ 1 := by linarith only [ξsmall,inv]
  filter_upwards [KotzigAlmostCoverUniform.whp 2 5 1 1 2 1 e e0,
    KotzigAlmostCoverScales.slack ξ ξ0,KotzigAlmostCoverScales.capacity_lower C C0,
    KotzigAlmostCoverScales.connectors ξ ξ0 ξ1 C C0,
    (inverse_power 1 (by decide) 1).eventually_le_const p0,
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually_ge_atTop (2/ξ)]
    with n good slack capacity connectors pl big
  intro hn m k k0 upper close res count covered Ω _ ρ nn V D w vl dl wl va ca
  let s := ⌊ξ*(n:ℝ)⌋₊
  let l := (k-7)/3
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have ku : k ≤ scale n := by have sq := Nat.sqrt_le (scale n); nlinarith
  have layers : l ≤ scale n := (Nat.div_le_self (k-7) 3).trans ((Nat.sub_le k 7).trans ku)
  have len : 3*l+7=k := by dsimp [l]; omega
  have small : m ≤ n/4 := count.trans (Nat.div_le_div_left (by nlinarith : 4 ≤ C*k) (by decide))
  have sUpper : (s:ℝ) ≤ ξ*n := Nat.floor_le (mul_nonneg ξ0.le nr.le)
  have sSmall : s ≤ n := Nat.floor_le_of_le (by nlinarith only [ξ1,nr])
  have sLower : ξ*n/2 ≤ (s:ℝ) := by
    have floor := Nat.lt_floor_add_one (ξ*(n:ℝ))
    have bound := (div_le_iff₀ ξ0).mp big
    change ξ*n < (s:ℝ)+1 at floor
    nlinarith only [floor,bound]
  have paths : ((m*(3*l+7):ℕ):ℝ) ≤ (1/(C:ℝ))*n := by
    rw [len]
    have h : m*(C*k) ≤ n := (Nat.mul_le_mul_right (C*k) count).trans (Nat.div_mul_le_self ..)
    have hR : (m:ℝ)*((C:ℝ)*k) ≤ n := by exact_mod_cast h
    have bound : (m:ℝ)*k ≤ (n:ℝ)/C := (le_div_iff₀ cr).mpr (by nlinarith only [hR])
    simpa only [Nat.cast_mul,one_div_mul_eq_div] using bound
  obtain ⟨vertex,colour,rich⟩ := KotzigAlmostCoverAllocation.fixed_gates hn (1/(C:ℝ)) ξ p
    (by positivity) p0 (by linarith only [p1]) coverage ξsmall paths sUpper
  obtain ⟨cl,c1,tl,t1,budget⟩ := connectors m l k close count layers
  obtain ⟨connector,deviation⟩ := KotzigAlmostCoverAllocation.connector (l:=l) ξ ξ0.le sLower
  exact good hn m s l small sSmall (by simpa only [pow_one] using layers)
    (capacity m s l k ku covered) (slack.2 l layers) (2*p) (3*(1/(C:ℝ))/4) p
    (ξ/16) (ξ/16) (ξ/16) (ξ/(128*((l:ℝ)+1))) (by linarith only [p1])
    (by linarith only [inv]) (by simpa only [pow_one] using pl) (by linarith only [p1])
    (by simpa only [pow_one] using cl) le_rfl le_rfl c1 c1 tl t1 budget connector deviation rich
    vertex colour ρ nn V D w vl dl wl va ca

end KotzigAlmostCoverChosen
