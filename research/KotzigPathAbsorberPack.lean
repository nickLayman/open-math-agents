import research.KotzigPathAbsorber

/-! # Disjoint witnesses for the one-in-one-hundred path absorber -/
namespace KotzigPathAbsorberPack
open Finset KotzigRandomSwitcher

structure Witness (n : ℕ) where
  vertices : Finset (Fin (2*n+1))
  palette : Finset (Fin n)

structure Witness.Works {n : ℕ} (hn : 0 < n) (u v : Fin (2*n+1))
    (c : Fin 100 ↪ Fin n) (g : Witness n) : Prop where
  vertex_size : g.vertices.card ≤ 1500
  palette_size : g.palette.card=694
  endpoints : Disjoint g.vertices {u,v}
  reserved : Disjoint g.palette (univ.image c)
  paths : ∀ j : Fin 100, ∃ P : Fin 696 → Fin (2*n+1), Function.Injective P ∧
    P 0=u ∧ P 695=v ∧ (∀ i : Fin 694, P i.castSucc.succ ∈ g.vertices) ∧
    Function.Injective (fun i : Fin 695 => nd n hn (P i.castSucc) (P i.succ)) ∧
    univ.image (fun i : Fin 695 => nd n hn (P i.castSucc) (P i.succ))=insert (c j) g.palette

theorem one {n : ℕ} (hn : 0 < n) (c : Fin 100 ↪ Fin n)
    (u v : Fin (2*n+1)) (uv : u ≠ v) (X : Finset (Fin (2*n+1))) (D : Finset (Fin n))
    (room : 101*X.card+200*D.card+40000 < 2*n+1) :
    ∃ g : Witness n, g.Works hn u v c ∧ Disjoint g.vertices X ∧ Disjoint g.palette D := by
  obtain ⟨C,U,cc,cf,uc,uf,paths⟩ := KotzigPathAbsorber.absorber hn c u v uv X D room
  refine ⟨⟨U,C⟩,⟨uc,cc,uf.mono_right ?_,cf.mono_right subset_union_left,paths⟩,
    uf.mono_right ?_,cf.mono_right subset_union_right⟩
  · intro x hx
    rcases mem_insert.mp hx with h|h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp h)))
  · intro x hx
    exact mem_insert_of_mem (mem_insert_of_mem hx)

theorem pack {n : ℕ} (hn : 0 < n) (c : Fin 100 ↪ Fin n)
    (u v : Fin (2*n+1)) (uv : u ≠ v) (X : Finset (Fin (2*n+1))) (D : Finset (Fin n))
    (m : ℕ) (room : 101*(X.card+1500*m)+200*(D.card+694*m)+40000 < 2*n+1) :
    ∃ G : Fin m → Witness n,
      (∀ i, (G i).Works hn u v c ∧ Disjoint (G i).vertices X ∧ Disjoint (G i).palette D) ∧
      Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
        Disjoint (G i).palette (G j).palette) := by
  classical
  obtain ⟨G,ok,apart⟩ := KotzigSwitcher.pack Witness.vertices Witness.palette 1500 694 m
    (fun _ g => g.Works hn u v c ∧ Disjoint g.vertices X ∧ Disjoint g.palette D) (by
      intro i Vdone Cdone hv hc
      have vi := i.isLt
      have vcap := card_union_le X Vdone
      have ccap := card_union_le D Cdone
      obtain ⟨g,works,vs,cs⟩ := one hn c u v uv (X ∪ Vdone) (D ∪ Cdone)
        (by omega)
      exact ⟨g,⟨works,vs.mono_right subset_union_left,cs.mono_right subset_union_left⟩,
        works.vertex_size,works.palette_size.le,vs.mono_right subset_union_right,cs.mono_right subset_union_right⟩)
  exact ⟨G,fun i => (ok i).1,apart⟩

end KotzigPathAbsorberPack
