import research.KotzigAlmostCoverSplit

/-! # Almost-cover paths using the original unused pools -/
namespace KotzigAlmostCoverParent
open Finset KotzigReservoir KotzigCoupling KotzigCyclicPrescribed
  KotzigAlmostCoverSplit KotzigAlmostCoverReservoirs KotzigRainbowPathFamily

theorem cover {n l m q δ b : ℕ} (hn : 0 < n)
    (V : Finset (Host n)) (D : Finset (Fin n)) (w : Fin n ⊕ Host n → Bool)
    (p R : ℝ) (ready : Ready (l:=l) hn V D w p R q δ b)
    (ends : (Fin m × Fin 2) ↪ Host n) (P : Finset (Fin n))
    (contains : D ∪ rainbowPool w ⊆ P)
    (capacity : ((l+1)*q:ℕ)+R ≤ (P.card:ℝ))
    (rich : (8*((l+1)*q):ℕ) < p^2*(n:ℝ)) (room : m+l*(3*δ) ≤ q)
    (fresh : Disjoint V (univ.image ends))
    (apart : Disjoint V (bitSet (fun x => w (.inr x))))
    (colours : Disjoint D (rainbowPool w)) (connectors : 14*m ≤ b) :
    ∃ F : Family (KotzigRandomSwitcher.nd n hn) (fun i => ends (i,0)) (fun i => ends (i,1))
      (V ∪ bitSet (fun x => w (.inr x))) (3*l+7), F.palette ⊆ P := by
  classical
  obtain ⟨X,W,C,xs,ws,cs,xw,ww,cc,good⟩ := ready
  have cv : univ.biUnion (fun i => bitSet (C i)) ⊆ D := by
    intro d hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
    exact cs i hi
  have vv : bitSet X ∪ univ.biUnion (fun j => bitSet (W j)) ⊆ V := by
    apply union_subset xs
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact ws j hj
  obtain ⟨F,palette⟩ := KotzigAlmostCoverReservoirs.cover hn X W C w p R good ends P
    ((union_subset_union cv (Subset.rfl)).trans contains) capacity rich xw ww room cc
    (colours.mono_left cv) (fresh.mono_left vv) (apart.mono_left vv) connectors
  refine ⟨⟨F.path,F.first,F.last,?_,F.rainbow⟩,palette⟩
  intro i j first last
  exact (union_subset_union vv (Subset.rfl)) (F.inside i j first last)

end KotzigAlmostCoverParent
