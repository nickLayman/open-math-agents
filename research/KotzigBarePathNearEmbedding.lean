import research.KotzigFixedNearEmbedding
import research.KotzigBarePathRetained

/-! # Near embedding of the shortcut tree under the Case B hypotheses -/
namespace KotzigBarePathNearEmbedding
open Classical Filter Topology Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigCyclicPrescribed KotzigStarCore KotzigExactRequest KotzigWalkBlocks
  KotzigThreshold KotzigCaseANearScales KotzigBarePathCore KotzigBarePathShortcut

theorem embed (C : ℕ) (C400 : 400 ≤ C) (q : ℝ) (q0 : 0 < q) (q6 : 6*q ≤ 1)
    (initial : 6*q ≤ (1/(1000*(C:ℝ)))^2/1048576) : ∀ᶠ n in atTop,
    ∀ (hn : 0 < n) (G : SimpleGraph (Fin (n+1))), G.IsTree →
      n/100 < (KotzigStarRemainder.retained G ((scale n)^4)).card →
    ∀ k : ℕ, k ≤ Nat.sqrt (scale n) → Nat.sqrt (scale n) < k+16680 →
    ∀ F : Blocks G (k+1) (n/(C*k)), (∀ z, G.degree (F.v z)=2) →
      ∃ (θ : KotzigNearEmbeddingFinite.Space n → ℝ)
        (V : KotzigNearEmbeddingFinite.Space n → Host n → Bool)
        (D : KotzigNearEmbeddingFinite.Space n → Fin n → Bool)
        (W : KotzigNearEmbeddingFinite.Space n → Field n)
        (g : KotzigNearEmbeddingFinite.Space n → core F ↪ Host n),
        (∀ w, 0 ≤ θ w) ∧ HasLaw θ V (fun _ => 1/4800) ∧
        HasLaw θ D (fun _ => (1-(1/10:ℝ))*KotzigBarePathDensity.missing n k C) ∧
        HasLaw θ W (rates (q/2) (q/2)) ∧
        (∀ w, Disjoint (bitSet (V w)) (verts (W w))) ∧
        (∀ w, Disjoint (bitSet (D w)) (rainbowPool (W w))) ∧
        prob θ (fun w => ¬Core hn (g w) (G.induce (core F : Set (Fin (n+1)))).Adj
          (univ \ (bitSet (V w) ∪ verts (W w)))
          (univ \ (bitSet (D w) ∪ rainbowPool (W w)))) ≤
          KotzigFixedNearError.error q (1/(1000*(C:ℝ))) n := by
  have C0 : 0 < C := by omega
  filter_upwards [KotzigFixedNearEmbedding.whole C C400 q q0 q6 initial,
    KotzigBarePathGeometry.sizes C C400,KotzigBarePathDensity.bounds C C0] with n near sizes bounds
  intro hn G tree retained k upper close F two
  have count : (core F).card+KotzigBarePathDensity.removed n k C=n+1 := by
    simpa only [KotzigBarePathDensity.removed,Fintype.card_fin] using core_card F
  obtain ⟨large,half,small,order,size,lo,hi⟩ := sizes k (core F).card upper close count
  let H := graph F (by omega)
  have ht : H.IsTree := KotzigBarePathShortcutTree.tree F large two tree
  have retainedH : (1/200:ℝ)*n ≤ (KotzigStarRemainder.retained H ((scale n)^4)).card :=
    KotzigBarePathGeometry.retained n k C _ _ C400 retained
      (KotzigBarePathRetained.retained_card F large two tree ((scale n)^4)) (bounds k upper close).2.2.1
  obtain ⟨θ,V,D,W,g,pos,vl,dl,wl,vd,dd,bound⟩ := near hn H ht (KotzigBarePathDensity.missing n k C) lo
    (by simpa only [Fintype.card_coe] using (show (core F).card ≤ n+1 by omega))
    (by simpa only [Fintype.card_coe] using order)
    (by simpa only [Fintype.card_coe] using half)
    (by simpa only [Fintype.card_coe] using size.le) retainedH
  refine ⟨θ,V,D,W,g,pos,vl,dl,wl,vd,dd,?_⟩
  refine (prob_mono θ pos ?_).trans bound
  intro w bad good
  apply bad
  exact ⟨fun ab xy eq => good.1 (.inl ab) (.inl xy) eq,good.2.1,
    fun x y adj => good.2.2 x y (.inl adj)⟩

end KotzigBarePathNearEmbedding
