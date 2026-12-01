import research.KotzigLayeredPaletteProbability
import research.KotzigRandomRepleteSet
import research.KotzigShortPathProbability
import research.KotzigFieldProjection
import research.KotzigAlmostCoverPathPalette
import research.KotzigRainbowPathFamily

/-! # Simultaneous reservoirs for the finite almost-cover construction -/
namespace KotzigAlmostCoverReservoirs
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigConditionalRepletion KotzigShortConnections KotzigRainbowPathFamily
  KotzigNibblePolynomialMargin

def reserved {n l : ℕ} (C : Fin l × Fin 2 → Fin n → Bool)
    (w : Fin n ⊕ Host n → Bool) : Finset (Fin n) :=
  univ.biUnion (fun i => bitSet (C i)) ∪ rainbowPool w

def Good {n l : ℕ} (hn : 0 < n) (X : Host n → Bool)
    (W : Fin l → Host n → Bool) (C : Fin l × Fin 2 → Fin n → Bool)
    (w : Fin n ⊕ Host n → Bool) (p R : ℝ) (q δ b : ℕ) : Prop :=
  Replete hn (bitSet X) (bitSet X) (p^2*n) ∧
  (∀ i : Fin l × Fin 2, (bitSet (W i.1)).card ≤ q+δ ∧
    middle hn (bitSet (W i.1)) (bitSet (C i)) q δ) ∧
  ((reserved C w).card:ℝ) ≤ R ∧ Robust hn (bitSet w) b

theorem cover {n l m q δ b : ℕ} (hn : 0 < n)
    (X : Host n → Bool) (W : Fin l → Host n → Bool)
    (C : Fin l × Fin 2 → Fin n → Bool) (w : Fin n ⊕ Host n → Bool)
    (p R : ℝ) (good : Good hn X W C w p R q δ b)
    (ends : (Fin m × Fin 2) ↪ Host n) (P : Finset (Fin n))
    (contains : reserved C w ⊆ P) (capacity : ((l+1)*q:ℕ)+R ≤ (P.card:ℝ))
    (rich : (8*((l+1)*q):ℕ) < p^2*(n:ℝ))
    (xw : ∀ j, Disjoint (bitSet X) (bitSet (W j)))
    (apart : Pairwise (fun j k => Disjoint (bitSet (W j)) (bitSet (W k))))
    (room : m+l*(3*δ) ≤ q)
    (cc : Pairwise (fun i j => Disjoint (bitSet (C i)) (bitSet (C j))))
    (dc : Disjoint (univ.biUnion (fun i => bitSet (C i))) (rainbowPool w))
    (fresh : Disjoint (bitSet X ∪ univ.biUnion (fun j => bitSet (W j))) (univ.image ends))
    (vw : Disjoint (bitSet X ∪ univ.biUnion (fun j => bitSet (W j)))
      (bitSet (fun x => w (.inr x)))) (connectors : 14*m ≤ b) :
    ∃ F : Family (KotzigRandomSwitcher.nd n hn) (fun i => ends (i,0)) (fun i => ends (i,1))
      (bitSet X ∪ univ.biUnion (fun j => bitSet (W j)) ∪ bitSet (fun x => w (.inr x)))
      (3*l+7), F.palette ⊆ P := by
  classical
  obtain ⟨replete,matching,size,robust⟩ := good
  have cap : (l+1)*q+(reserved C w).card ≤ P.card := by
    exact_mod_cast (show (((l+1)*q:ℕ):ℝ)+(reserved C w).card ≤ P.card by linarith)
  have field : (rainbowPool w).disjSum (bitSet (fun x => w (.inr x)))=bitSet w := by
    ext x
    cases x <;> simp [rainbowPool,bitSet]
  obtain ⟨path,first,last,inside,rain,colours⟩ := KotzigAlmostCoverPathPalette.cover hn ends
    (bitSet X) (bitSet (fun x => w (.inr x))) (fun j => bitSet (W j)) P (rainbowPool w)
    (fun i => bitSet (C i)) contains cap (fun d _ => by exact_mod_cast rich.trans_le (replete d))
    xw (fun j => (matching (j,0)).1) apart room (fun j s => (matching (j,s)).2) cc dc
    fresh vw (field.symm ▸ robust) connectors
  refine ⟨⟨path,first,last,inside,rain⟩,?_⟩
  intro d hd
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hd
  exact colours i j

theorem palette_failure {n l : ℕ} {Ω : Type*} [Fintype Ω]
    (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω)
    (C : (Fin l × Fin 2) → Ω → Fin n → Bool) (w : Ω → Fin n ⊕ Host n → Bool)
    (r c v t : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (cl : ∀ i, HasLaw ρ (C i) (fun _ => r)) (wl : HasLaw ρ w (rates c v)) :
    prob ρ (fun ω => ((2*l*r+c)+2*t*(2*l+1))*n <
      ((reserved (fun i => C i ω) (w ω)).card:ℝ)) ≤
      (2*l+1)*Real.exp (-t^2*n) := by
  classical
  let D : Option (Fin l × Fin 2) → Ω → Fin n → Bool
    | none => fun ω d => w ω (.inl d)
    | some i => C i
  let rate : Option (Fin l × Fin 2) → ℝ
    | none => c
    | some _ => r
  have law : ∀ i, HasLaw ρ (D i) (fun _ => rate i) := by
    intro i
    cases i with
    | none => exact (KotzigFieldProjection.marginals ρ w c v wl).2
    | some i => exact cl i
  have bound := KotzigLayeredPaletteProbability.union_upper ρ nn D rate t
    (fun i => by cases i <;> assumption) (fun i => by cases i <;> assumption) t0 t1 law
  have union (ω) : univ.biUnion (fun i => bitSet (D i ω))=reserved (fun i => C i ω) (w ω) := by
    ext d
    constructor
    · intro hd
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
      cases i with
      | none => exact mem_union_right _ hi
      | some i => exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
    · intro hd
      rcases mem_union.mp hd with h|h
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨some i,mem_univ _,hi⟩
      · exact mem_biUnion.mpr ⟨none,mem_univ _,h⟩
  simpa [union,rate,Fintype.sum_option,mul_comm,mul_left_comm,mul_assoc,add_comm] using bound

theorem failure {n l : ℕ} (hn : 0 < n) (largeN : 16 ≤ n)
    (A B : ℕ) (r β : ℝ) (r0 : 0 < r) (r1 : r < 1) (b0 : 0 < β) (b1 : β ≤ 1)
    (e0 : 0 < KotzigLayeredReservoirProbability.eta A B n)
    (e1 : KotzigLayeredReservoirProbability.eta A B n ≤ 1/8)
    (eg : KotzigLayeredReservoirProbability.eta A B n ≤ tolerance (r^2/5) (β/20)/20)
    (eb : KotzigLayeredReservoirProbability.eta A B n ≤ β/10)
    (er : KotzigLayeredReservoirProbability.eta A B n ≤ (1-r)/2)
    (room : 10 ≤ KotzigLayeredReservoirProbability.eta A B n*n)
    (cubic : 18 ≤ (KotzigLayeredReservoirProbability.eta A B n)^3*n)
    (large : 72*(6:ℝ)^4 ≤ (tolerance (r^2/5) (β/20))^3*(5*n+2))
    (p c v s t : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (s0 : 0 ≤ s)
    (sc : s ≤ c) (sv : s ≤ v) (c1 : c ≤ 1) (v1 : v ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (b : ℕ) (budget : (b:ℝ) ≤ s^5*n/128)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω)
    (X : Ω → Host n → Bool) (W : Fin l → Ω → Host n → Bool)
    (C : (Fin l × Fin 2) → Ω → Fin n → Bool) (w : Ω → Fin n ⊕ Host n → Bool)
    (xl : HasLaw ρ X (fun _ => p)) (vl : ∀ j, HasLaw ρ (W j) (fun _ => r/2))
    (cl : ∀ i, HasLaw ρ (C i) (fun _ => r)) (wl : HasLaw ρ w (rates c v)) :
    prob ρ (fun ω => ¬Good hn (X ω) (fun j => W j ω) (fun i => C i ω) (w ω)
      p (((2*l*r+c)+2*t*(2*l+1))*n) ⌊r*n⌋₊ ⌊β*n⌋₊ b) ≤
      2*n*Real.exp (-p^4*n/192) + (2*l)*KotzigLayeredReservoirProbability.error A B n +
      (2*l+1)*Real.exp (-t^2*n) + (2*n+1)^2*Real.exp (1-s^5*n/64) := by
  classical
  let E ω := ¬Replete hn (bitSet (X ω)) (bitSet (X ω)) (p^2*n)
  let F ω := ∃ i : Fin l × Fin 2, ¬((bitSet (W i.1 ω)).card ≤ ⌊r*n⌋₊+⌊β*n⌋₊ ∧
    middle hn (bitSet (W i.1 ω)) (bitSet (C i ω)) ⌊r*n⌋₊ ⌊β*n⌋₊)
  let G ω := ((2*l*r+c)+2*t*(2*l+1))*n < ((reserved (fun i => C i ω) (w ω)).card:ℝ)
  let H ω := ¬Robust hn (bitSet (w ω)) b
  have a : prob ρ E ≤ 2*n*Real.exp (-p^4*n/192) :=
    KotzigRandomRepleteSet.law_failure hn p p0 p1 ρ X xl
  have bnd : prob ρ F ≤ (2*l)*KotzigLayeredReservoirProbability.error A B n := by
    simpa [F,mul_comm] using KotzigLayeredReservoirProbability.family_failure hn A B r β
      r0 r1 b0 b1 e0 e1 eg eb er room cubic large ρ nn (fun i : Fin l × Fin 2 => W i.1) C
      (fun i => vl i.1) cl
  have cnd : prob ρ G ≤ (2*l+1)*Real.exp (-t^2*n) :=
    palette_failure ρ nn C w r c v t r0.le r1.le (s0.trans sc) c1 t0 t1 cl wl
  have d : prob ρ H ≤ (2*n+1)^2*Real.exp (1-s^5*n/64) := by
    exact (wl _).trans_le (KotzigShortPathProbability.unequal_rate hn largeN c v s s0 sc sv c1 v1 b budget)
  have combine : prob ρ (fun ω => ¬Good hn (X ω) (fun j => W j ω) (fun i => C i ω) (w ω)
      p (((2*l*r+c)+2*t*(2*l+1))*n) ⌊r*n⌋₊ ⌊β*n⌋₊ b) ≤
      prob ρ E+prob ρ F+prob ρ G+prob ρ H := by
    unfold prob
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro ω _
    have eq : ¬Good hn (X ω) (fun j => W j ω) (fun i => C i ω) (w ω)
      p (((2*l*r+c)+2*t*(2*l+1))*n) ⌊r*n⌋₊ ⌊β*n⌋₊ b ↔ E ω ∨ F ω ∨ G ω ∨ H ω := by
      simp only [Good,E,F,G,H,not_and_or,not_forall,not_le]
    dsimp only
    simp only [eq]
    by_cases e : E ω <;> by_cases f : F ω <;> by_cases g : G ω <;> by_cases h : H ω <;>
      simp [e,f,g,h] <;> linarith [nn ω]
  linarith only [combine,a,bnd,cnd,d]

end KotzigAlmostCoverReservoirs
