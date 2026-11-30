import research.KotzigRandomPathAbsorber

/-! # Pack path absorbers for different endpoints and colour requests -/
namespace KotzigPathReservoirPacking
open Finset KotzigReservoir KotzigCoupling KotzigPathAbsorberPack KotzigRandomPathAbsorber

theorem pad {n : ℕ} (large : 100 ≤ n) (R : Finset (Fin n)) (small : R.card ≤ 100) :
    ∃ c : Fin 100 ↪ Fin n, R ⊆ univ.image c := by
  classical
  obtain ⟨S,rs,_,size⟩ := exists_subsuperset_card_eq (subset_univ R) small
    (show 100 ≤ (univ : Finset (Fin n)).card by simpa using large)
  let e : Fin 100 ≃ S := (Fintype.equivFinOfCardEq (by simp [size])).symm
  let c : Fin 100 ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨c,fun d hd => ?_⟩
  exact mem_image.mpr ⟨e.symm ⟨d,rs hd⟩,mem_univ _,by simp [c]⟩

theorem pack {n m k : ℕ} (hn : 0 < n)
    (w : Fin n ⊕ Fin (2*n+1) → Bool) (good : Good hn k w)
    (u v : Fin m → Fin (2*n+1)) (uv : ∀ i, u i ≠ v i)
    (c : Fin m → Fin 100 ↪ Fin n) (X : Finset (Fin (2*n+1))) (D : Finset (Fin n))
    (room : X.card+D.card+2194*m ≤ k) :
    ∃ G : Fin m → Witness n,
      (∀ i, (G i).Works hn (u i) (v i) (c i) ∧
        (G i).vertices ⊆ bitSet (fun x => w (.inr x)) ∧
        (G i).palette ⊆ rainbowPool w ∧ Disjoint (G i).vertices X ∧ Disjoint (G i).palette D) ∧
      Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
        Disjoint (G i).palette (G j).palette) := by
  classical
  obtain ⟨G,ok,apart⟩ := KotzigSwitcher.pack Witness.vertices Witness.palette 1500 694 m
    (fun i g => g.Works hn (u i) (v i) (c i) ∧
      g.vertices ⊆ bitSet (fun x => w (.inr x)) ∧ g.palette ⊆ rainbowPool w ∧
      Disjoint g.vertices X ∧ Disjoint g.palette D) (by
      intro i Vdone Cdone hv hc
      have vc := card_union_le X Vdone
      have cc := card_union_le D Cdone
      have ilt := i.isLt
      obtain ⟨g,works,vs,cs⟩ := good (u i) (v i) (uv i) (c i) (X ∪ Vdone) (D ∪ Cdone)
        (by omega)
      have vf : Disjoint g.vertices (X ∪ Vdone) := disjoint_left.mpr
        (fun x hx => (mem_sdiff.mp (vs hx)).2)
      have cf : Disjoint g.palette (D ∪ Cdone) := disjoint_left.mpr
        (fun d hd => (mem_sdiff.mp (cs hd)).2)
      exact ⟨g,⟨works,vs.trans sdiff_subset,cs.trans sdiff_subset,
        vf.mono_right subset_union_left,cf.mono_right subset_union_left⟩,
        works.vertex_size,works.palette_size.le,
        vf.mono_right subset_union_right,cf.mono_right subset_union_right⟩)
  exact ⟨G,fun i => (ok i).1,apart⟩

end KotzigPathReservoirPacking
