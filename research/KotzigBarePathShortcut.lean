import research.KotzigBarePathCore

/-! # Shortcutting disjoint bare paths preserves connectedness -/
namespace KotzigBarePathShortcut
open Finset SimpleGraph KotzigWalkBlocks KotzigBarePathCore
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A} [DecidableRel G.Adj]
  {k m : ℕ}

def left (F : Blocks G (k+1) m) (i : Fin m) : core F :=
  ⟨F.v (i,0),(at_vertex F i 0).mpr (.inl rfl)⟩
def right (F : Blocks G (k+1) m) (i : Fin m) : core F :=
  ⟨F.v (i,Fin.last k),(at_vertex F i (Fin.last k)).mpr (.inr rfl)⟩

theorem ends_ne (F : Blocks G (k+1) m) (k0 : 0 < k) (i : Fin m) : left F i ≠ right F i := by
  intro eq
  have same := F.v.injective (congrArg Subtype.val eq)
  have values := congrArg (fun z : Fin m × Fin (k+1) => z.2.val) same
  dsimp only [Fin.val_zero,Fin.val_last] at values
  omega

def graph (F : Blocks G (k+1) m) (k0 : 0 < k) : SimpleGraph (core F) where
  Adj x y := G.Adj x.val y.val ∨ ∃ i, (x=left F i ∧ y=right F i) ∨ (x=right F i ∧ y=left F i)
  symm.symm x y h := by
    rcases h with edge|⟨i,⟨hx,hy⟩|⟨hx,hy⟩⟩
    · exact .inl edge.symm
    · exact .inr ⟨i,.inr ⟨hy,hx⟩⟩
    · exact .inr ⟨i,.inl ⟨hy,hx⟩⟩
  loopless.irrefl x h := by
    rcases h with edge|⟨i,⟨hx,hy⟩|⟨hx,hy⟩⟩
    · exact G.loopless.irrefl _ edge
    · exact ends_ne F k0 i (hx.symm.trans hy)
    · exact ends_ne F k0 i (hy.symm.trans hx)

theorem removed (F : Blocks G (k+1) m) (x : A) (h : x ∉ core F) :
    ∃ (i : Fin m) (j : Fin (k+1)), 0 < j.val ∧ j.val < k ∧ F.v (i,j)=x := by
  apply (mem_interior F x).mp
  simpa only [core,mem_sdiff,mem_univ,true_and,not_not] using h

noncomputable def project (F : Blocks G (k+1) m) (x : A) : core F :=
  if h : x ∈ core F then ⟨x,h⟩ else left F (Classical.choose (removed F x h))

theorem fixed (F : Blocks G (k+1) m) (x : core F) : project F x.val=x := by
  simp only [project,dif_pos x.property]

theorem internal (F : Blocks G (k+1) m) (i : Fin m) (j : Fin (k+1))
    (j0 : 0 < j.val) (jk : j.val < k) : project F (F.v (i,j))=left F i := by
  have off : F.v (i,j) ∉ core F := by
    rw [at_vertex]
    omega
  rw [project,dif_neg off]
  obtain ⟨a,a0,ak,eq⟩ := Classical.choose_spec (removed F (F.v (i,j)) off)
  have same := F.v.injective eq
  have index := congrArg (fun z : Fin m × Fin (k+1) => z.1) same
  exact congrArg (left F) index

theorem on_path (F : Blocks G (k+1) m) (i : Fin m) (j : Fin (k+1)) :
    project F (F.v (i,j))=left F i ∨ project F (F.v (i,j))=right F i := by
  by_cases zero : j.val=0
  · have eq : j=0 := Fin.ext zero
    subst j
    exact .inl (fixed F (left F i))
  by_cases last : j.val=k
  · have eq : j=Fin.last k := Fin.ext last
    subst j
    exact .inr (fixed F (right F i))
  · exact .inl (internal F i j (by omega) (by omega))

theorem path_lift (F : Blocks G (k+1) m) (k0 : 0 < k) (i : Fin m) (a b : Fin (k+1)) :
    project F (F.v (i,a))=project F (F.v (i,b)) ∨
      (graph F k0).Adj (project F (F.v (i,a))) (project F (F.v (i,b))) := by
  rcases on_path F i a with ha|ha <;> rcases on_path F i b with hb|hb
  · exact .inl (ha.trans hb.symm)
  · exact .inr (.inr ⟨i,.inl ⟨ha,hb⟩⟩)
  · exact .inr (.inr ⟨i,.inr ⟨ha,hb⟩⟩)
  · exact .inl (ha.trans hb.symm)

theorem adjacent (F : Blocks G (k+1) m) (k0 : 0 < k) (two : ∀ z, G.degree (F.v z)=2)
    (x y : A) (edge : G.Adj x y) :
    project F x=project F y ∨ (graph F k0).Adj (project F x) (project F y) := by
  have from_inner (u v : A) (uv : G.Adj u v) (off : u ∉ core F) :
      project F u=project F v ∨ (graph F k0).Adj (project F u) (project F v) := by
    obtain ⟨i,j,j0,jk,rfl⟩ := removed F u off
    let a : Fin (k+1) := ⟨j.val-1,by omega⟩
    let b : Fin (k+1) := ⟨j.val+1,by omega⟩
    rcases only F two i a j b (by dsimp [a]; omega) rfl v uv with eq|eq
    · rw [eq]
      exact path_lift F k0 i j a
    · rw [eq]
      exact path_lift F k0 i j b
  by_cases xc : x ∈ core F
  · by_cases yc : y ∈ core F
    · rw [show project F x=⟨x,xc⟩ from fixed F ⟨x,xc⟩,
        show project F y=⟨y,yc⟩ from fixed F ⟨y,yc⟩]
      exact .inr (.inl edge)
    · exact (from_inner y x edge.symm yc).imp Eq.symm (fun h => h.symm)
  · exact from_inner x y edge xc

theorem connected (F : Blocks G (k+1) m) (k0 : 0 < k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.Connected) : (graph F k0).Connected := by
  have reach {a b : A} (w : G.Walk a b) : (graph F k0).Reachable (project F a) (project F b) := by
    induction w with
    | nil => exact .rfl
    | cons edge rest ih =>
      rcases adjacent F k0 two _ _ edge with eq|adj
      · exact eq ▸ ih
      · exact adj.reachable.trans ih
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y => ?_,original.nonempty.map (project F)⟩
  obtain ⟨w⟩ := original x.val y.val
  simpa only [fixed] using reach w

end KotzigBarePathShortcut
