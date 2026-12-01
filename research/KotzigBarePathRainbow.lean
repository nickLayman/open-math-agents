import research.KotzigBarePathExtension
import research.KotzigBarePathEdges
import research.KotzigCoreLeaves

/-! # Rainbow extension across all removed bare paths -/
namespace KotzigBarePathRainbow
open Classical Finset SimpleGraph KotzigWalkBlocks KotzigBarePathCore KotzigBarePathShortcut
  KotzigBarePathExtension KotzigRainbowPathFamily KotzigCoreLeaves
variable {A V K : Type*} [Fintype A] [DecidableEq A] [DecidableEq K] {G : SimpleGraph A}
  {k m : ℕ}

omit [DecidableEq K] in
theorem path_view (F : Blocks G (k+1) m) (c : V → V → K) (sym : ∀ x y, c x y=c y x)
    (g : core F ↪ V) (U : Finset V) (fresh : ∀ x, g x ∉ U)
    (P : Family c (fun i => g (left F i)) (fun i => g (right F i)) U k)
    (x y : A) (path : ∃ (i : Fin m) (j : Fin k),
      (x=F.v (i,j.castSucc) ∧ y=F.v (i,j.succ)) ∨
      (x=F.v (i,j.succ) ∧ y=F.v (i,j.castSucc))) :
    ∃ z : Fin m × Fin k, s(x,y)=KotzigBarePathShortcutTree.edge F z ∧
      c (extend F c g U fresh P x) (extend F c g U fresh P y)=
        c (P.path (z.1,z.2.castSucc)) (P.path (z.1,z.2.succ)) := by
  obtain ⟨i,j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := path
  · exact ⟨(i,j),rfl,by rw [extend_path,extend_path]⟩
  · exact ⟨(i,j),by simp [KotzigBarePathShortcutTree.edge],by rw [extend_path,extend_path,sym]⟩

theorem rainbow (F : Blocks G (k+1) m) (large : 2 ≤ k)
    (two : ∀ z, G.degree (F.v z)=2) (original : G.IsTree)
    (c : V → V → K) (sym : ∀ x y, c x y=c y x) (g : core F ↪ V)
    (U : Finset V) (fresh : ∀ x, g x ∉ U)
    (P : Family c (fun i => g (left F i)) (fun i => g (right F i)) U k)
    (old : Rainbow c g (G.induce (core F : Set A)).Adj)
    (disjoint : ∀ x y : core F, G.Adj x.val y.val → c (g x) (g y) ∉ P.palette) :
    Rainbow c (extend F c g U fresh P) G.Adj := by
  let f := extend F c g U fresh P
  have fc (x : core F) : f x.val=g x := extend_core F c g U fresh P x
  have pc (z : Fin m × Fin k) : c (P.path (z.1,z.2.castSucc)) (P.path (z.1,z.2.succ)) ∈ P.palette :=
    mem_image_of_mem _ (mem_univ z)
  intro a b x y ab xy eq
  rcases KotzigBarePathEdges.classify F large two original a b ab with ⟨ac,bc⟩|ap
  · let a' : core F := ⟨a,ac⟩
    let b' : core F := ⟨b,bc⟩
    have cab : c (f a) (f b)=c (g a') (g b') := by rw [fc a',fc b']
    rcases KotzigBarePathEdges.classify F large two original x y xy with ⟨xc,yc⟩|xp
    · let x' : core F := ⟨x,xc⟩
      let y' : core F := ⟨y,yc⟩
      have cxy : c (f x) (f y)=c (g x') (g y') := by rw [fc x',fc y']
      have same : c (g a') (g b')=c (g x') (g y') := cab.symm.trans (eq.trans cxy)
      rcases old (u:=a') (v:=b') (x:=x') (y:=y') ab xy same with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact .inl ⟨congrArg Subtype.val h1,congrArg Subtype.val h2⟩
      · exact .inr ⟨congrArg Subtype.val h1,congrArg Subtype.val h2⟩
    · obtain ⟨z,_,hz⟩ := path_view F c sym g U fresh P x y xp
      exact (disjoint a' b' ab ((cab.symm.trans (eq.trans hz)).symm ▸ pc z)).elim
  · obtain ⟨z,az,cz⟩ := path_view F c sym g U fresh P a b ap
    rcases KotzigBarePathEdges.classify F large two original x y xy with ⟨xc,yc⟩|xp
    · let x' : core F := ⟨x,xc⟩
      let y' : core F := ⟨y,yc⟩
      have cxy : c (f x) (f y)=c (g x') (g y') := by rw [fc x',fc y']
      exact (disjoint x' y' xy ((cz.symm.trans (eq.trans cxy)) ▸ pc z)).elim
    · obtain ⟨w,xw,cw⟩ := path_view F c sym g U fresh P x y xp
      have zw : z=w := P.rainbow (cz.symm.trans (eq.trans cw))
      have same : s(a,b)=s(x,y) := az.trans ((congrArg (KotzigBarePathShortcutTree.edge F) zw).trans xw.symm)
      exact Sym2.eq_iff.mp same

end KotzigBarePathRainbow
