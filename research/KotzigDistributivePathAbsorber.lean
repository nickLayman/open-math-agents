import research.KotzigPathDistribution

/-! # Distributive absorption by internally disjoint 695-edge rainbow paths

Finite form of the path-template construction in MPS Lemma 5.6.
-/
namespace KotzigDistributivePathAbsorber
open Finset KotzigReservoir KotzigCoupling KotzigPathAbsorberPack KotzigRandomPathAbsorber
open KotzigPathDistribution KotzigRandomSwitcher

theorem absorber {n h k b : ℕ} (hn : 0 < n) (large : 100 ≤ n) (hh : 0 < h)
    (w : Fin n ⊕ Fin (2*n+1) → Bool) (good : Good hn b w)
    (u v : Fin (3*h) → Fin (2*n+1)) (uv : ∀ i, u i ≠ v i)
    (X : Finset (Fin (2*n+1)))
    (D C : Finset (Fin n)) (dpool : D ⊆ rainbowPool w) (dis : Disjoint D C)
    (size : D.card+k=3*h) (ks : k ≤ C.card) (cs : C.card ≤ h)
    (room : X.card+(D ∪ C).card+2194*(3*h) ≤ b) :
    ∃ U A, U ⊆ bitSet (fun x => w (.inr x)) ∧ Disjoint U X ∧ U.card ≤ 1500*(3*h) ∧
      A ⊆ rainbowPool w ∧ Disjoint A C ∧ A.card=695*(3*h)-k ∧
      ∀ F ⊆ C, F.card=k → Paths hn u v U (A ∪ F) := by
  classical
  obtain ⟨req,properties,route⟩ := KotzigPalette.assign hh D C dis size ks cs
  choose c includes using fun i => KotzigPathReservoirPacking.pad large (req i) (properties i).2.2
  obtain ⟨G,ok,apart⟩ := KotzigPathReservoirPacking.pack hn w good u v uv c X (D ∪ C) room
  let U := univ.biUnion (fun i => (G i).vertices)
  let B := univ.biUnion (fun i => (G i).palette)
  have upool : U ⊆ bitSet (fun x => w (.inr x)) := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (ok i).2.1 hi
  have ufresh : Disjoint U X := by
    apply disjoint_left.mpr
    intro x hx hX
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (ok i).2.2.2.1 hi hX
  have usize : U.card ≤ 1500*(3*h) := by
    simpa [U,Nat.mul_comm] using card_biUnion_le_card_mul univ
      (fun i => (G i).vertices) 1500 (fun i _ => (ok i).1.vertex_size)
  have bpool : B ⊆ rainbowPool w := by
    intro d hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
    exact (ok i).2.2.1 hi
  have bfresh : Disjoint B (D ∪ C) := by
    apply disjoint_left.mpr
    intro d hd hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
    exact disjoint_left.mp (ok i).2.2.2.2 hi hr
  have bsize : B.card=694*(3*h) := by
    dsimp [B]
    rw [card_biUnion (fun _ _ _ _ ne => (apart ne).2)]
    simp only [(fun i => (ok i).1.palette_size),sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  refine ⟨U,B ∪ D,upool,ufresh,usize,union_subset bpool dpool,
    disjoint_union_left.mpr ⟨bfresh.mono_right subset_union_right,dis⟩,?_,?_⟩
  · rw [card_union_of_disjoint (bfresh.mono_right subset_union_left),bsize]
    omega
  · intro F fc fs
    obtain ⟨sel,choice,image⟩ := route F fc fs
    obtain ⟨P,paths,palettes,colours⟩ := select hn u v c G (fun i => (ok i).1)
      (D ∪ C) (fun i => (ok i).2.2.2.2) (fun _ _ ne => (apart ne).2)
      sel (fun i => includes i (choice i)) (fun i => (properties i).2.1 (choice i))
    have vertices : Pairwise (fun i j =>
        Disjoint (univ.image (fun s : Fin 694 => P i s.castSucc.succ))
          (univ.image (fun s : Fin 694 => P j s.castSucc.succ))) := by
      intro i j ne
      apply (apart ne).1.mono
      · intro x hx
        obtain ⟨s,_,rfl⟩ := mem_image.mp hx
        exact (paths i).2.2.2.1 s
      · intro x hx
        obtain ⟨s,_,rfl⟩ := mem_image.mp hx
        exact (paths j).2.2.2.1 s
    refine ⟨P,fun i => ⟨(paths i).1,(paths i).2.1,(paths i).2.2.1,?_,
      (paths i).2.2.2.2⟩,vertices,palettes,?_⟩
    · intro j
      exact mem_biUnion.mpr ⟨i,mem_univ _,(paths i).2.2.2.1 j⟩
    · rw [colours,image]
      exact (union_assoc B D F).symm

theorem chain {n h k b : ℕ} (hn : 0 < n) (large : 100 ≤ n) (hh : 0 < h)
    (w : Fin n ⊕ Fin (2*n+1) → Bool) (good : Good hn b w)
    (a : Fin (3*h+1) ↪ Fin (2*n+1)) (D C : Finset (Fin n))
    (dpool : D ⊆ rainbowPool w) (dis : Disjoint D C)
    (size : D.card+k=3*h) (ks : k ≤ C.card) (cs : C.card ≤ h)
    (room : (3*h+1)+(D ∪ C).card+2194*(3*h) ≤ b) :
    ∃ U A, U ⊆ bitSet (fun x => w (.inr x)) ∧ Disjoint U (univ.image a) ∧
      U.card ≤ 1500*(3*h) ∧ A ⊆ rainbowPool w ∧ Disjoint A C ∧ A.card=695*(3*h)-k ∧
      ∀ F ⊆ C, F.card=k → ∃ R : Fin (695*(3*h)+1) → Fin (2*n+1),
        Function.Injective R ∧ R 0=a 0 ∧ R (Fin.last (695*(3*h)))=a (Fin.last (3*h)) ∧
        (∀ j, R j ∈ univ.image a ∪ U) ∧
        Function.Injective (fun j : Fin (695*(3*h)) => nd n hn (R j.castSucc) (R j.succ)) ∧
        univ.image (fun j : Fin (695*(3*h)) => nd n hn (R j.castSucc) (R j.succ))=A ∪ F := by
  classical
  have uv (i : Fin (3*h)) : a i.castSucc ≠ a i.succ := by
    intro eq
    have val := congrArg Fin.val (a.injective eq)
    simp only [Fin.val_castSucc,Fin.val_succ] at val
    omega
  have cap : (univ.image a).card+(D ∪ C).card+2194*(3*h) ≤ b := by
    simpa [card_image_of_injective _ a.injective] using room
  obtain ⟨U,A,up,uf,us,ap,af,ac,paths⟩ := absorber hn large hh w good
    (fun i => a i.castSucc) (fun i => a i.succ) uv (univ.image a) D C dpool dis size ks cs cap
  exact ⟨U,A,up,uf,us,ap,af,ac,fun F fc fs => Paths.chain hn a U (A ∪ F) uf (paths F fc fs)⟩

end KotzigDistributivePathAbsorber
