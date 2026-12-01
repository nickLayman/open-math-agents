import research.KotzigBarePathInterface
import research.KotzigPathFinishingReindex

/-! # Finite completion of a tree with disjoint bare paths -/
namespace KotzigBarePathCompletion
open Classical Finset SimpleGraph KotzigWalkBlocks KotzigBarePathCore KotzigBarePathShortcut
  KotzigCyclicPrescribed KotzigRandomSwitcher KotzigCoreLeaves KotzigReservoir KotzigCoupling
  KotzigStarCore KotzigRainbowPathFamily
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A} {k m : ℕ}

theorem complete (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree)
    {n m₁ m₂ m₃ : ℕ} (hn : 0 < n) (size : Fintype.card A=n+1) (count : m₁+m₂+m₃=m)
    (V : Finset (Host n)) (D : Finset (Fin n)) (W : Fin n ⊕ Host n → Bool)
    (g : core F ↪ Host n)
    (base : Core hn g (G.induce (core F : Set A)).Adj
      (univ \ (V ∪ bitSet (fun x => W (.inr x)))) (univ \ (D ∪ rainbowPool W)))
    (finish : KotzigParentPathFinishing.Finishes hn m₁ m₂ m₃ k V D W) :
    ∃ f : A ↪ Host n, Rainbow (nd n hn) f G.Adj := by
  let U := V ∪ bitSet (fun x => W (.inr x))
  let T := univ \ KotzigCorePalette.used hn (G.induce (core F : Set A)) g
  have fresh (x : core F) : g x ∉ U := (mem_sdiff.mp (base.2.1 x)).2
  have contains : D ∪ rainbowPool W ⊆ T :=
    KotzigCorePalette.avoided hn (G.induce (core F : Set A)) g (D ∪ rainbowPool W)
      (fun x y adj => (mem_sdiff.mp (base.2.2 x y adj)).2)
  have total : T.card=m*k := KotzigBarePathInterface.unused_card F large two original hn size g base.1
  let E := (KotzigBarePathInterface.ends F (by omega)).trans g
  have separate : Disjoint U (univ.image E) := by
    apply Finset.disjoint_left.mpr
    intro x hx he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact fresh (KotzigBarePathInterface.ends F (by omega) z) hx
  obtain ⟨Q,palette⟩ := KotzigPathFinishingReindex.family hn count V D W finish E separate T contains total
  let P : Family (nd n hn) (fun i => g (left F i)) (fun i => g (right F i)) U k := Q
  have pal : P.palette=T := palette
  refine ⟨KotzigBarePathExtension.extend F (nd n hn) g U fresh P,?_⟩
  apply KotzigBarePathRainbow.rainbow F large two original (nd n hn) (nd_symm hn) g U fresh P base.1
  intro x y adj member
  rw [pal] at member
  exact (mem_sdiff.mp member).2 ((KotzigCorePalette.mem_used hn (G.induce (core F : Set A)) g _).mpr
    ⟨x,y,adj,rfl⟩)

end KotzigBarePathCompletion
