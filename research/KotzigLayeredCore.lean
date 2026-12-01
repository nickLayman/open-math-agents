import research.KotzigLayeredMatching
import research.KotzigLayeredPaths

/-! # Rainbow core paths through almost-complete matching layers -/
namespace KotzigLayeredCore
open Finset KotzigLayeredPaths

theorem paths {J V K : Type*} [Fintype J] [DecidableEq J] [DecidableEq V] [DecidableEq K]
    {l m δ : ℕ} (c : V → V → K) (E : ((Fin (l+1) × J) × Fin 2) ↪ V)
    (X : Finset V) (S T : Fin l → Finset J) (W : Fin l → Finset V)
    (f : ∀ j, S j ↪ V) (g : ∀ j, T j ↪ V) (B L H : Finset K)
    (inside : ∀ j x s, E ((j,x),s) ∈ X)
    (fresh : ∀ j, Disjoint X (W j))
    (sf : ∀ j x, f j x ∈ W j) (sg : ∀ j x, g j x ∈ W j)
    (small : ∀ j, (W j).card ≤ Fintype.card J+δ)
    (sl : ∀ j, Fintype.card J ≤ (S j).card+δ)
    (tl : ∀ j, Fintype.card J ≤ (T j).card+δ)
    (apart : Pairwise (fun j k => Disjoint (W j) (W k)))
    (room : m+l*(3*δ) ≤ Fintype.card J)
    (erain : Function.Injective (fun p : Fin (l+1) × J => c (E (p,0)) (E (p,1))))
    (lrain : ∀ j (s : S j) k (t : S k),
      c (E ((j.castSucc,s),1)) (f j s)=c (E ((k.castSucc,t),1)) (f k t) → j=k ∧ (s:J)=t)
    (hrain : ∀ j (s : T j) k (t : T k),
      c (g j s) (E ((j.succ,s),0))=c (g k t) (E ((k.succ,t),0)) → j=k ∧ (s:J)=t)
    (ep : ∀ j x, c (E ((j,x),0)) (E ((j,x),1)) ∈ B)
    (lp : ∀ j (s : S j), c (E ((j.castSucc,s),1)) (f j s) ∈ L)
    (hp : ∀ j (s : T j), c (g j s) (E ((j.succ,s),0)) ∈ H)
    (bl : Disjoint B L) (bh : Disjoint B H) (lh : Disjoint L H) :
    ∃ R : (Fin m × Fin (3*l+2)) ↪ V,
      (∀ i j, R (i,j) ∈ X ∪ univ.biUnion W) ∧
      Function.Injective (fun p : Fin m × Fin (3*l+1) => c (R (p.1,p.2.castSucc)) (R (p.1,p.2.succ))) ∧
      ∀ i (j : Fin (3*l+1)), c (R (i,j.castSucc)) (R (i,j.succ)) ∈ B ∪ L ∪ H := by
  classical
  obtain ⟨a,z,track⟩ := KotzigLayeredMatching.tracks S T W f g sf sg small sl tl apart room
  choose s t sa ta sz tz using track
  let edges : ((Fin m × Fin (l+1)) × Fin 2) ↪ V := ⟨fun p => E ((p.1.2,a p.1.2 p.1.1),p.2),by
    rintro ⟨⟨i,j⟩,u⟩ ⟨⟨k,h⟩,v⟩ eq
    have ee := E.injective eq
    dsimp only at ee
    have jh := congrArg (fun p => p.1.1) ee
    dsimp at jh
    subst h
    have ik : i=k := (a j).injective (congrArg (fun p => p.1.2) ee)
    have uv : u=v := congrArg (fun p => p.2) ee
    exact Prod.ext (Prod.ext ik rfl) uv⟩
  have zp (i j) : z (i,j) ∈ W j := (sz i j).symm ▸ sf j (s i j)
  obtain ⟨R,re,rz⟩ := arrange edges z (fun i j u k h eq =>
    disjoint_left.mp (fresh h) (inside j (a j i) u) (eq.symm ▸ zp k h))
  obtain ⟨ce,cl,ch⟩ := colours c edges z R re rz
  have le (i j) : c (edges ((i,j.castSucc),1)) (z (i,j))=
      c (E ((j.castSucc,s i j),1)) (f j (s i j)) := by
    change c (E ((j.castSucc,a j.castSucc i),1)) (z (i,j))=_
    rw [sa,sz]
  have he (i j) : c (z (i,j)) (edges ((i,j.succ),0))=
      c (g j (t i j)) (E ((j.succ,t i j),0)) := by
    change c (z (i,j)) (E ((j.succ,a j.succ i),0))=_
    rw [ta,tz]
  have li : Function.Injective (fun p : Fin m × Fin l => c (edges ((p.1,p.2.castSucc),1)) (z p)) := by
    rintro ⟨i,j⟩ ⟨k,h⟩ eq
    dsimp only at eq
    rw [le,le] at eq
    obtain ⟨jh,st⟩ := lrain j (s i j) h (s k h) eq
    subst h
    exact Prod.ext ((a j.castSucc).injective ((sa i j).trans (st.trans (sa k j).symm))) rfl
  have hi : Function.Injective (fun p : Fin m × Fin l => c (z p) (edges ((p.1,p.2.succ),0))) := by
    rintro ⟨i,j⟩ ⟨k,h⟩ eq
    dsimp only at eq
    rw [he,he] at eq
    obtain ⟨jh,st⟩ := hrain j (t i j) h (t k h) eq
    subst h
    exact Prod.ext ((a j.succ).injective ((ta i j).trans (st.trans (ta k j).symm))) rfl
  have ei : Function.Injective (fun p : Fin m × Fin (l+1) => c (edges (p,0)) (edges (p,1))) := by
    rintro ⟨i,j⟩ ⟨k,h⟩ eq
    have e := @erain (j,a j i) (h,a h k) eq
    have jh := congrArg Prod.fst e
    dsimp at jh
    subst h
    exact Prod.ext ((a j).injective (congrArg Prod.snd e)) rfl
  have ecp (i j) : c (edges ((i,j),0)) (edges ((i,j),1)) ∈ B := ep j (a j i)
  have lcp (i j) : c (edges ((i,j.castSucc),1)) (z (i,j)) ∈ L := by rw [le]; exact lp j _
  have hcp (i j) : c (z (i,j)) (edges ((i,j.succ),0)) ∈ H := by rw [he]; exact hp j _
  refine ⟨R,?_,?_,?_⟩
  · intro i j
    rcases vertex_cases j with ⟨h,u,rfl⟩|⟨h,rfl⟩
    · rw [re]
      exact mem_union_left _ (inside h (a h i) u)
    · rw [rz]
      exact mem_union_right _ (mem_biUnion.mpr ⟨h,mem_univ _,zp i h⟩)
  · exact rainbow _ _ _ _ ce cl ch ei li hi
      (fun p q eq => disjoint_left.mp bl (ecp p.1 p.2) (eq.symm ▸ lcp q.1 q.2))
      (fun p q eq => disjoint_left.mp bh (ecp p.1 p.2) (eq.symm ▸ hcp q.1 q.2))
      (fun p q eq => disjoint_left.mp lh (lcp p.1 p.2) (eq.symm ▸ hcp q.1 q.2))
  · intro i j
    rcases edge_cases j with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩
    · rw [ce]
      exact mem_union_left _ (mem_union_left _ (ecp i h))
    · rw [cl]
      exact mem_union_left _ (mem_union_right _ (lcp i h))
    · rw [ch]
      exact mem_union_right _ (hcp i h)

end KotzigLayeredCore
