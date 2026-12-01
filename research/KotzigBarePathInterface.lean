import research.KotzigBarePathRainbow
import research.KotzigCorePalette
import research.KotzigInteriorBarePaths

/-! # Endpoint, palette, and input adapters for the bare-path construction -/
namespace KotzigBarePathInterface
open Classical Finset SimpleGraph KotzigWalkBlocks KotzigBarePathCore KotzigBarePathShortcut
  KotzigCyclicPrescribed KotzigRandomSwitcher KotzigCoreLeaves
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A} {k m : ℕ}

def endpointIndex (k : ℕ) (j : Fin 2) : Fin (k+1) := ⟨if j.val=0 then 0 else k,by split_ifs <;> omega⟩

theorem endpointIndex_injective (k0 : 0 < k) : Function.Injective (endpointIndex k) := by
  intro a b eq
  have values := congrArg Fin.val eq
  dsimp [endpointIndex] at values
  apply Fin.ext
  split_ifs at values <;> omega

def ends (F : Blocks G (k+1) m) (k0 : 0 < k) : (Fin m × Fin 2) ↪ core F where
  toFun z := ⟨F.v (z.1,endpointIndex k z.2),(at_vertex F z.1 _).mpr (by
    dsimp [endpointIndex]
    split_ifs <;> simp_all)⟩
  inj' := by
    intro a b eq
    have same := F.v.injective (congrArg Subtype.val eq)
    have first := congrArg (fun z : Fin m × Fin (k+1) => z.1) same
    change a.1=b.1 at first
    exact Prod.ext first (endpointIndex_injective k0 (congrArg (fun z : Fin m × Fin (k+1) => z.2) same))

@[simp] theorem ends_first (F : Blocks G (k+1) m) (k0 : 0 < k) (i : Fin m) :
    ends F k0 (i,0)=left F i := rfl
@[simp] theorem ends_last (F : Blocks G (k+1) m) (k0 : 0 < k) (i : Fin m) :
    ends F k0 (i,1)=right F i := rfl

theorem unused_card (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree)
    {n : ℕ} (hn : 0 < n) (size : Fintype.card A=n+1)
    (g : core F ↪ Host n) (rain : Rainbow (nd n hn) g (G.induce (core F : Set A)).Adj) :
    (univ \ KotzigCorePalette.used hn (G.induce (core F : Set A)) g).card=m*k := by
  have count := KotzigCorePalette.card_used hn (G.induce (core F : Set A)) g rain
  have edges := KotzigBarePathEdges.core_count F large two original
  have total := original.card_edgeFinset
  have comp := card_sdiff_add_card_eq_card (subset_univ (KotzigCorePalette.used hn (G.induce (core F : Set A)) g))
  simp only [card_univ,Fintype.card_fin] at comp
  simp only [← SimpleGraph.card_edgeSet,← Nat.card_eq_fintype_card] at count edges total size
  omega

omit [DecidableEq A] in
theorem blocks {N M l : ℕ} (count : M ≤ N) (length : l+8340=k)
    (Q : Fin N → Fin (k+1) → A)
    (inj : ∀ a i b j, Q a i=Q b j → a=b ∧ i=j)
    (adj : ∀ a (j : Fin k), G.Adj (Q a j.castSucc) (Q a j.succ))
    (bare : ∀ a (j : Fin (k+1)), 0 < j.val → j.val < k → G.degree (Q a j)=2) :
    ∃ F : Blocks G (l+1) M, ∀ z, G.degree (F.v z)=2 := by
  obtain ⟨P,pi,pa,pd⟩ := KotzigInteriorBarePaths.trim G count length Q inj adj bare
  let f : (Fin M × Fin (l+1)) ↪ A := ⟨fun z => P z.1 z.2,by
    intro x y eq
    obtain ⟨a,b⟩ := pi x.1 x.2 y.1 y.2 eq
    exact Prod.ext a b⟩
  refine ⟨⟨f,?_⟩,fun z => pd z.1 z.2⟩
  intro i a b step
  let j : Fin l := ⟨a.val,by omega⟩
  have first : j.castSucc=a := Fin.ext rfl
  have last : j.succ=b := Fin.ext step
  change G.Adj (P i a) (P i b)
  simpa only [first,last] using pa i j

end KotzigBarePathInterface
