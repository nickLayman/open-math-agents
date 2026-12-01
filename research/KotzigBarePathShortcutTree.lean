import research.KotzigBarePathShortcut

/-! # The shortcut graph is a tree
Connectedness and an edge-count upper bound suffice. No unproved assumption
about distinct shortcut edges or absent chords is needed.
-/
namespace KotzigBarePathShortcutTree
open Finset SimpleGraph KotzigWalkBlocks KotzigBarePathCore KotzigBarePathShortcut
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A} [DecidableRel G.Adj]
  {k m : ℕ}

def edge (F : Blocks G (k+1) m) (z : Fin m × Fin k) : Sym2 A :=
  s(F.v (z.1,z.2.castSucc),F.v (z.1,z.2.succ))

theorem edge_injective (F : Blocks G (k+1) m) : Function.Injective (edge F) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  rcases Sym2.eq_iff.mp eq with ⟨first,last⟩|⟨first,last⟩
  · have same := F.v.injective first
    have indices := congrArg (fun z : Fin m × Fin (k+1) => z.1) same
    have positions := congrArg (fun z : Fin m × Fin (k+1) => z.2.val) same
    exact Prod.ext indices (Fin.ext positions)
  · have x := congrArg (fun z : Fin m × Fin (k+1) => z.2.val) (F.v.injective first)
    have y := congrArg (fun z : Fin m × Fin (k+1) => z.2.val) (F.v.injective last)
    dsimp only [Fin.val_castSucc,Fin.val_succ] at x y
    omega

theorem edge_mem (F : Blocks G (k+1) m) (z : Fin m × Fin k) : edge F z ∈ G.edgeFinset := by
  exact (G.mem_edgeFinset).mpr (F.chain z.1 z.2.castSucc z.2.succ rfl)

theorem edge_not_core (F : Blocks G (k+1) m) (large : 2 ≤ k) (z : Fin m × Fin k) :
    ¬(edge F z).toFinset ⊆ core F := by
  intro h
  have first := h (by simp [edge] : F.v (z.1,z.2.castSucc) ∈ (edge F z).toFinset)
  have last := h (by simp [edge] : F.v (z.1,z.2.succ) ∈ (edge F z).toFinset)
  have a := (at_vertex F z.1 z.2.castSucc).mp first
  have b := (at_vertex F z.1 z.2.succ).mp last
  simp only [Fin.val_castSucc,Fin.val_succ] at a b
  omega

theorem core_edges (F : Blocks G (k+1) m) (large : 2 ≤ k) :
    (G.induce (core F : Set A)).edgeFinset.card+m*k ≤ G.edgeFinset.card := by
  classical
  let old := G.edgeFinset.filter (fun e => e.toFinset ⊆ core F)
  let paths := univ.image (edge F)
  have size : paths.card=m*k := by
    simp only [paths,card_image_of_injective _ (edge_injective F),card_univ,Fintype.card_prod,Fintype.card_fin]
  have dis : Disjoint old paths := by
    apply Finset.disjoint_left.mpr
    intro e ho hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    exact edge_not_core F large z (mem_filter.mp ho).2
  have sub : old ∪ paths ⊆ G.edgeFinset := by
    apply union_subset (filter_subset _ _)
    intro e he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact edge_mem F z
  have count := card_le_card sub
  rw [card_union_of_disjoint dis,size] at count
  simpa only [old,G.card_filter_edgeFinset_toFinset_subset] using count

open Classical in
theorem shortcut_edges (F : Blocks G (k+1) m) (k0 : 0 < k) :
    (graph F k0).edgeFinset.card ≤ (G.induce (core F : Set A)).edgeFinset.card+m := by
  classical
  let extra := univ.image (fun i => s(left F i,right F i))
  have size : extra.card ≤ m := by simpa [extra] using card_image_le (s:=univ) (f:=fun i => s(left F i,right F i))
  have sub : (graph F k0).edgeFinset ⊆ (G.induce (core F : Set A)).edgeFinset ∪ extra := by
    intro z hz
    induction z using Sym2.ind with
    | _ a b =>
      have h : (graph F k0).Adj a b := by simpa using hz
      rcases h with old|⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact mem_union_left _ (by simpa using old)
      · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,by simp⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left size _))

theorem tree (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree) :
    (graph F (by omega)).IsTree := by
  classical
  have k0 : 0 < k := by omega
  have conn := connected F k0 two original.connected
  have upper := shortcut_edges F k0
  have old := core_edges F large
  have vertices := core_card F
  have edges := original.card_edgeFinset
  have relation : m*k=m*(k-1)+m := by
    calc
      _ = m*(k-1+1) := congrArg (m*·) (by omega)
      _ = _ := by ring
  have bound : (graph F k0).edgeFinset.card+1 ≤ (core F).card := by omega
  have lower : (core F).card ≤ (graph F k0).edgeFinset.card+1 := by
    simpa only [Nat.card_eq_fintype_card,← edgeFinset_card,Fintype.card_coe] using
      conn.card_vert_le_card_edgeSet_add_one
  apply isTree_iff_connected_and_card.mpr
  refine ⟨conn,?_⟩
  simpa only [Nat.card_eq_fintype_card,← edgeFinset_card,Fintype.card_coe] using
    (le_antisymm bound lower)

end KotzigBarePathShortcutTree
