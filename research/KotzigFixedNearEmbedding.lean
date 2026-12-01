import research.KotzigBarePathGeometry
import research.KotzigFixedNearError
import research.KotzigNearTreeUniform

/-! # Whole-tree near embedding with fixed-density reservoirs -/
namespace KotzigFixedNearEmbedding
open Classical Filter Topology Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigCyclicPrescribed KotzigStarCore KotzigAnchoredStarsFinite KotzigExactRequest
  KotzigThreshold KotzigCaseANearScales

theorem whole (C : ℕ) (C400 : 400 ≤ C) (q : ℝ) (q0 : 0 < q) (q6 : 6*q ≤ 1)
    (initial : 6*q ≤ (1/(1000*(C:ℝ)))^2/1048576) : ∀ᶠ n in atTop,
    ∀ (hn : 0 < n) {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A),
      G.IsTree → ∀ e : ℝ, 9/(10*(C:ℝ)) ≤ e →
      Fintype.card A ≤ n+1 → 4*(d n)^2 ≤ Fintype.card A →
      (n:ℝ)/2 ≤ Fintype.card A → (Fintype.card A:ℝ) ≤ (1-e)*n →
      (1/200:ℝ)*n ≤ (KotzigStarRemainder.retained G ((scale n)^4)).card →
      ∃ (θ : KotzigNearEmbeddingFinite.Space n → ℝ)
        (V : KotzigNearEmbeddingFinite.Space n → Host n → Bool)
        (D : KotzigNearEmbeddingFinite.Space n → Fin n → Bool)
        (W : KotzigNearEmbeddingFinite.Space n → Field n)
        (g : KotzigNearEmbeddingFinite.Space n → A ↪ Host n),
        (∀ w, 0 ≤ θ w) ∧ HasLaw θ V (fun _ => 1/4800) ∧
        HasLaw θ D (fun _ => (1-(1/10:ℝ))*e) ∧ HasLaw θ W (rates (q/2) (q/2)) ∧
        (∀ w, Disjoint (bitSet (V w)) (verts (W w))) ∧
        (∀ w, Disjoint (bitSet (D w)) (rainbowPool (W w))) ∧
        prob θ (fun w => ¬Core hn (g w) G.Adj
          (univ \ (bitSet (V w) ∪ verts (W w)))
          (univ \ (bitSet (D w) ∪ rainbowPool (W w)))) ≤
          KotzigFixedNearError.error q (1/(1000*(C:ℝ))) n := by
  have cr : (0:ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have β0 : (0:ℝ) < 1/(1000*(C:ℝ)) := by positivity
  filter_upwards [KotzigFixedNearScales.gates q (1/(1000*(C:ℝ))) q0 β0,
    KotzigCaseACoreScales.pruning_gates] with n gates prune
  intro hn A _ _ G tree e lower ambient order half size retained
  have dens := KotzigBarePathGeometry.density_gates C C400 e lower
  let K : Finset A := univ
  have ktree : (G.induce (K : Set A)).IsTree := by
    have eq : (K : Set A)=Set.univ := by ext x; simp [K]
    rw [eq]
    exact G.induceUnivIso.isTree_iff.mpr tree
  have marked : K.card ≤ (d n)^3*K.card := by
    have positive : 1 ≤ (d n)^3 := by
      have h : 0 < d n := by have h := gates.2.1; omega
      have hp := pow_pos h 3
      omega
    nlinarith
  obtain ⟨θ,V,D,W,g,pos,vl,dl,wl,vd,dd,bound⟩ :=
    KotzigNearTreeUniform.embed G tree.isAcyclic K K ktree (subset_refl _) n (d n) ((scale n)^4)
      hn gates.1 gates.2.1 ambient (by simpa only [K,card_univ] using order) marked
      (1/200) e (1/10) q (1/(1000*(C:ℝ))) (by norm_num) dens.1 (by norm_num) (by norm_num)
      q0 q6 β0 dens.2.1 dens.2.2.1 dens.2.2.2.1
      (by simpa only [K,card_univ] using half) (by simpa only [K,card_univ] using size)
      retained (by simpa only [Nat.cast_pow] using prune.1) prune.2
      gates.2.2.1 gates.2.2.2.1 initial gates.2.2.2.2.1 gates.2.2.2.2.2
  let f (w : KotzigNearEmbeddingFinite.Space n) : A ↪ Host n :=
    ⟨fun x => g w ⟨x,mem_univ x⟩,fun _ _ eq => congrArg Subtype.val ((g w).injective eq)⟩
  refine ⟨θ,V,D,W,f,pos,?_,dl,wl,vd,dd,?_⟩
  · convert vl using 1 <;> norm_num
  · refine (prob_mono θ pos ?_).trans bound
    intro w bad good
    apply bad
    have core := good.1
    refine ⟨?_,fun x => core.2.1 ⟨x,mem_univ x⟩,?_⟩
    · intro a b x y ab xy eq
      rcases core.1 (u:=⟨a,mem_univ a⟩) (v:=⟨b,mem_univ b⟩)
        (x:=⟨x,mem_univ x⟩) (y:=⟨y,mem_univ y⟩) ab xy eq with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact .inl ⟨congrArg Subtype.val h1,congrArg Subtype.val h2⟩
      · exact .inr ⟨congrArg Subtype.val h1,congrArg Subtype.val h2⟩
    · intro a b ab
      exact core.2.2 ⟨a,mem_univ a⟩ ⟨b,mem_univ b⟩ ab

end KotzigFixedNearEmbedding
