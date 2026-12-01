import Mathlib.Tactic

/-! # Exact colour bookkeeping for the three-stage path finisher -/
namespace KotzigPathPaletteBalance
open Finset

theorem balance {K : Type*} [DecidableEq K] (A B D G F : Finset K) (s t u v : ℕ)
    (ab : Disjoint A B) (abd : Disjoint (A ∪ B) D)
    (ga : G ⊆ A) (gc : G.card=u) (ac : A.card=u+s)
    (rf : A \ G ⊆ F) (fb : F ⊆ (A \ G) ∪ B) (fc : F.card=v)
    (bc : B.card+s=v+t) :
    (B \ F).card=t ∧ Disjoint G F ∧ Disjoint (G ∪ F) (D ∪ (B \ F)) ∧
      G ∪ F ∪ (D ∪ (B \ F))=A ∪ B ∪ D := by
  have rs : (A \ G).card=s := by rw [card_sdiff_of_subset ga,gc,ac]; omega
  have split : F=(A \ G) ∪ (F ∩ B) := by
    ext d
    constructor
    · intro hd
      rcases mem_union.mp (fb hd) with h|h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨hd,h⟩)
    · intro hd
      rcases mem_union.mp hd with h|h
      · exact rf h
      · exact (mem_inter.mp h).1
  have dis : Disjoint (A \ G) (F ∩ B) := ab.mono sdiff_subset inter_subset_right
  have count : F.card=s+(F ∩ B).card := by
    conv_lhs => rw [split,card_union_of_disjoint dis,rs]
  have rest : (B \ F).card=t := by
    have h := card_sdiff_add_card_inter B F
    rw [inter_comm B F] at h
    omega
  have gf : Disjoint G F := by
    apply disjoint_left.mpr
    intro d hg hf
    rcases mem_union.mp (fb hf) with h|h
    · exact (mem_sdiff.mp h).2 hg
    · exact disjoint_left.mp ab (ga hg) h
  have gfd : Disjoint (G ∪ F) (D ∪ (B \ F)) := by
    apply disjoint_left.mpr
    intro d used later
    rcases mem_union.mp later with hd|hd
    · apply disjoint_left.mp abd _ hd
      rcases mem_union.mp used with hg|hf
      · exact mem_union_left _ (ga hg)
      · rcases mem_union.mp (fb hf) with ha|hb
        · exact mem_union_left _ (mem_sdiff.mp ha).1
        · exact mem_union_right _ hb
    · rcases mem_union.mp used with hg|hf
      · exact disjoint_left.mp ab (ga hg) (mem_sdiff.mp hd).1
      · exact (mem_sdiff.mp hd).2 hf
  refine ⟨rest,gf,gfd,?_⟩
  ext d
  constructor
  · intro hd
    simp only [mem_union] at hd ⊢
    rcases hd with (hg|hf)|(hd|hb)
    · exact Or.inl (Or.inl (ga hg))
    · rcases mem_union.mp (fb hf) with ha|hb
      · exact Or.inl (Or.inl (mem_sdiff.mp ha).1)
      · exact Or.inl (Or.inr hb)
    · exact Or.inr hd
    · exact Or.inl (Or.inr (mem_sdiff.mp hb).1)
  · intro hd
    simp only [mem_union] at hd ⊢
    rcases hd with (ha|hb)|hd
    · by_cases hg : d ∈ G
      · exact Or.inl (Or.inl hg)
      · exact Or.inl (Or.inr (rf (mem_sdiff.mpr ⟨ha,hg⟩)))
    · by_cases hf : d ∈ F
      · exact Or.inl (Or.inr hf)
      · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨hb,hf⟩))
    · exact Or.inr (Or.inl hd)

end KotzigPathPaletteBalance
