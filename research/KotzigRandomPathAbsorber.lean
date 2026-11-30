import research.KotzigPathAbsorberPack
import research.KotzigWeightedBlocks

/-! # Random reservoirs retain path absorbers after bounded deletions -/
namespace KotzigRandomPathAbsorber
open Finset KotzigReservoir KotzigCoupling KotzigPathAbsorberPack

def block {n : ℕ} (g : Witness n) : Finset (Fin n ⊕ Fin (2*n+1)) :=
  g.palette.disjSum g.vertices

def Available {n : ℕ} (hn : 0 < n) (u v : Fin (2*n+1)) (c : Fin 100 ↪ Fin n)
    (V : Finset (Fin (2*n+1))) (C : Finset (Fin n)) : Prop :=
  ∃ g : Witness n, g.Works hn u v c ∧ g.vertices ⊆ V ∧ g.palette ⊆ C

def Robust {n : ℕ} (hn : 0 < n) (u v : Fin (2*n+1)) (c : Fin 100 ↪ Fin n)
    (k : ℕ) (w : Fin n ⊕ Fin (2*n+1) → Bool) : Prop :=
  ∀ X : Finset (Fin (2*n+1)), ∀ D : Finset (Fin n), X.card+D.card ≤ k →
    Available hn u v c (bitSet (fun x => w (.inr x)) \ X) (rainbowPool w \ D)

theorem contained {n : ℕ} (g : Witness n) (w : Fin n ⊕ Fin (2*n+1) → Bool) :
    block g ⊆ bitSet w ↔
      g.vertices ⊆ bitSet (fun x => w (.inr x)) ∧ g.palette ⊆ rainbowPool w := by
  constructor
  · intro h
    constructor
    · intro x hx
      have := h (show Sum.inr x ∈ block g by simpa [block] using hx)
      simpa [bitSet] using this
    · intro d hd
      have := h (show Sum.inl d ∈ block g by simpa [block] using hd)
      simpa [bitSet,rainbowPool] using this
  · rintro ⟨hv,hc⟩ a ha
    cases a with
    | inl d => simpa [bitSet,rainbowPool] using hc (by simpa [block] using ha)
    | inr x => simpa [bitSet] using hv (by simpa [block] using ha)

theorem separated {n m : ℕ} (G : Fin m → Witness n)
    (apart : Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
      Disjoint (G i).palette (G j).palette)) :
    Pairwise (fun i j => Disjoint (block (G i)) (block (G j))) := by
  intro i j ne
  apply disjoint_left.mpr
  intro a hi hj
  cases a with
  | inl d =>
    exact disjoint_left.mp (apart ne).2 (by simpa [block] using hi)
      (by simpa [block] using hj)
  | inr x =>
    exact disjoint_left.mp (apart ne).1 (by simpa [block] using hi)
      (by simpa [block] using hj)

theorem block_probability {n : ℕ} (g : Witness n) (p q : ℝ) :
    (∏ a ∈ block g, rates q p a) = q^g.palette.card*p^g.vertices.card := by
  simp [block,prod_disjSum,rates]

set_option maxRecDepth 4096 in
theorem probability_lower {n : ℕ} (hn : 0 < n) (u v : Fin (2*n+1))
    (c : Fin 100 ↪ Fin n) (g : Witness n) (works : g.Works hn u v c)
    (p q : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) :
    p^1500*q^694 ≤ ∏ a ∈ block g, rates q p a := by
  rw [block_probability,works.palette_size,mul_comm (q^694)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one p0 p1 works.vertex_size) (pow_nonneg q0 _)

theorem retained {n m : ℕ} (hn : 0 < n) (u v : Fin (2*n+1)) (c : Fin 100 ↪ Fin n)
    (G : Fin m → Witness n) (works : ∀ i, (G i).Works hn u v c)
    (apart : Pairwise (fun i j => Disjoint (block (G i)) (block (G j))))
    (k : ℕ) (w : Fin n ⊕ Fin (2*n+1) → Bool)
    (many : k < (univ.filter (fun i => block (G i) ⊆ bitSet w)).card) :
    Robust hn u v c k w := by
  classical
  intro X D cap
  let s := univ.filter (fun i => block (G i) ⊆ bitSet w)
  have room : (D.disjSum X).card < s.card := by rw [card_disjSum]; dsimp [s]; omega
  obtain ⟨i,hi,clean⟩ := KotzigWeightedBlocks.avoid s (fun i => block (G i))
    (fun _ _ _ _ ne => apart ne) (D.disjSum X) room
  have inside := (contained (G i) w).mp (mem_filter.mp hi).2
  refine ⟨G i,works i,?_,?_⟩
  · intro x hx
    refine mem_sdiff.mpr ⟨inside.1 hx,fun hX => ?_⟩
    exact disjoint_left.mp clean (show Sum.inr x ∈ block (G i) by simpa [block] using hx)
      (by simpa using hX)
  · intro d hd
    refine mem_sdiff.mpr ⟨inside.2 hd,fun hD => ?_⟩
    exact disjoint_left.mp clean (show Sum.inl d ∈ block (G i) by simpa [block] using hd)
      (by simpa using hD)

theorem failure {n : ℕ} (hn : 0 < n) (u v : Fin (2*n+1)) (uv : u ≠ v)
    (c : Fin 100 ↪ Fin n) (p q : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (m k : ℕ) (room : 290300*m+40000 < 2*n+1) :
    mass (rates q p) (fun w => ¬Robust hn u v c k w) ≤
      2^k*(1-p^1500*q^694/2)^m := by
  classical
  obtain ⟨G,good,apart⟩ := pack hn c u v uv ∅ ∅ m (by simp only [card_empty,zero_add]; omega)
  have sep := separated G apart
  have rp0 : ∀ a : Fin n ⊕ Fin (2*n+1), 0 ≤ rates q p a := by
    intro a; cases a <;> assumption
  have rp1 : ∀ a : Fin n ⊕ Fin (2*n+1), rates q p a ≤ 1 := by
    intro a; cases a <;> assumption
  have estimate := KotzigWeightedBlocks.tail (rates q p) rp0 rp1 univ (fun i => block (G i))
    (fun _ _ _ _ ne => sep ne) (p^1500*q^694)
    (fun i _ => probability_lower hn u v c (G i) (good i).1 p q p0 p1 q0) k
  have inclusion (w) (bad : ¬Robust hn u v c k w) :
      (univ.filter (fun i => block (G i) ⊆ bitSet w)).card ≤ k := by
    by_contra h
    exact bad (retained hn u v c G (fun i => (good i).1) sep k w (by omega))
  apply le_trans ?_ (by simpa using estimate)
  unfold mass
  apply sum_le_sum
  intro w _
  have nn := weight_nonneg (rates q p) rp0 rp1 w
  by_cases bad : ¬Robust hn u v c k w
  · simp [bad,inclusion w bad]
  · simp only [if_neg bad]
    split <;> positivity

def Good {n : ℕ} (hn : 0 < n) (k : ℕ) (w : Fin n ⊕ Fin (2*n+1) → Bool) : Prop :=
  ∀ u v : Fin (2*n+1), u ≠ v → ∀ c : Fin 100 ↪ Fin n, Robust hn u v c k w

set_option maxRecDepth 4096 in
theorem uniform_failure {n : ℕ} (hn : 0 < n) (p q : ℝ)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (m k : ℕ) (room : 290300*m+40000 < 2*n+1) :
    mass (rates q p) (fun w => ¬Good hn k w) ≤
      ((2*n+1)^2*n^100:ℕ)*(2^k*(1-p^1500*q^694/2)^m) := by
  classical
  let J := (Fin (2*n+1) × Fin (2*n+1)) × (Fin 100 ↪ Fin n)
  let B : ℝ := 2^k*(1-p^1500*q^694/2)^m
  let bad (j : J) (w : Fin n ⊕ Fin (2*n+1) → Bool) :=
    j.1.1 ≠ j.1.2 ∧ ¬Robust hn j.1.1 j.1.2 j.2 k w
  have prod1 : p^1500*q^694 ≤ 1 :=
    (mul_le_mul (pow_le_one₀ p0 p1) (pow_le_one₀ q0 q1)
      (pow_nonneg q0 _) zero_le_one).trans_eq (one_mul 1)
  have B0 : 0 ≤ B := mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have nn (w : Fin n ⊕ Fin (2*n+1) → Bool) : 0 ≤ weight (rates q p) w :=
    weight_nonneg _ (fun a => by cases a <;> assumption) (fun a => by cases a <;> assumption) w
  have single (j : J) : mass (rates q p) (bad j) ≤ B := by
    by_cases uv : j.1.1 = j.1.2
    · simpa [mass,bad,uv] using B0
    · simpa [bad,uv] using failure hn j.1.1 j.1.2 uv j.2 p q p0 p1 q0 q1 m k room
  have union := union_bound univ (weight (rates q p)) (fun w _ => nn w)
    (univ : Finset J) bad B (by
      intro j _
      calc
        _ = mass (rates q p) (bad j) := by
          unfold mass
          apply sum_congr rfl
          intro w _
          by_cases h : bad j w <;> simp [h]
        _ ≤ B := single j)
  have events (w : Fin n ⊕ Fin (2*n+1) → Bool) :
      (¬Good hn k w) ↔ ∃ j ∈ (univ : Finset J), bad j w := by
    constructor
    · intro h
      simp only [Good,not_forall] at h
      obtain ⟨u,v,h⟩ := h
      have uv : u ≠ v := by tauto
      have hc : ∃ c, ¬Robust hn u v c k w := by simpa [uv] using h
      obtain ⟨c,hc⟩ := hc
      exact ⟨⟨(u,v),c⟩,mem_univ _,uv,hc⟩
    · rintro ⟨⟨⟨u,v⟩,c⟩,_,uv,h⟩ good
      exact h (good u v uv c)
  have count : Fintype.card (Fin 100 ↪ Fin n) ≤ n^100 := by
    simpa using Fintype.card_le_of_injective
      (fun c : Fin 100 ↪ Fin n => (c : Fin 100 → Fin n))
      (fun _ _ h => DFunLike.coe_injective h)
  have jc : Fintype.card J ≤ (2*n+1)^2*n^100 := by
    simpa [J,pow_two] using Nat.mul_le_mul_left ((2*n+1)*(2*n+1)) count
  have jc' : (Fintype.card J : ℝ) ≤ ((2*n+1)^2*n^100:ℕ) := by exact_mod_cast jc
  calc
    _ ≤ (Fintype.card J:ℝ)*B := by simpa [mass,events] using union
    _ ≤ _ := mul_le_mul_of_nonneg_right jc' B0

end KotzigRandomPathAbsorber
