import research.KotzigCaseBPrepared

/-! # Catalogue Case B: the complete bare-path rainbow construction -/
namespace KotzigCaseBCatalogue
open Classical Filter Topology Finset SimpleGraph KotzigThreshold KotzigCyclicPrescribed

theorem caseB : ∀ᶠ (n : ℕ) in atTop,
    let L := 2 ^ Nat.sqrt (Nat.log 2 n)
    ∀ (T : SimpleGraph (Fin (n+1))) [DecidableRel T.Adj],
      T.IsTree →
      n/100 < (univ.filter (fun w : Fin (n+1) =>
        ¬(T.degree w=1 ∧ ∃ v, T.Adj v w ∧ L^4 ≤
          (univ.filter (fun u => T.Adj v u ∧ T.degree u=1)).card))).card →
      ∀ k : ℕ, 0 < k → k ≤ Nat.sqrt L → Nat.sqrt L < k+8340 → k%12=7 → 695 ∣ k →
        (∃ Q : Fin (n/(6400*k)) → Fin (k+1) → Fin (n+1),
          (∀ a i b j, Q a i=Q b j → a=b ∧ i=j) ∧
          (∀ a (j : Fin k), T.Adj (Q a j.castSucc) (Q a j.succ)) ∧
          (∀ a (j : Fin (k+1)), 0 < j.val → j.val < k → T.degree (Q a j)=2)) →
        ∃ g : Fin (n+1) ↪ Fin (2*n+1),
          ∀ u v w z, T.Adj u v → T.Adj w z →
            (g u-g v=g w-g z ∨ g u-g v=g z-g w) → s(u,v)=s(w,z) := by
  filter_upwards [KotzigCaseBPrepared.embedding,KotzigPathParameters.length_growth 16680,
    eventually_ge_atTop 1] with n embed long hn
  intro L T _ tree core k k0 upper close res dvd paths
  letI : DecidableRel T.Adj := fun _ _ => Classical.propDecidable _
  have retained : n/100 < (KotzigStarRemainder.retained T ((scale n)^4)).card := by
    simpa only [KotzigStarRemainder.retained,scale,root,← SimpleGraph.card_neighborSet_eq_degree,
      ← Nat.card_eq_fintype_card] using core
  have large : 16680 ≤ k := (long k close).le
  let l := k-8340
  have length : l+8340=k := Nat.sub_add_cancel (by omega)
  have lengths := KotzigInteriorBarePaths.lengths k large res dvd
  have available : n/(KotzigCaseBPrepared.C*l) ≤ n/(6400*k) :=
    KotzigInteriorBarePaths.available n k KotzigCaseBPrepared.C large (by norm_num [KotzigCaseBPrepared.C])
  obtain ⟨Q,inj,adj,bare⟩ := paths
  have bare' : ∀ a (j : Fin (k+1)), 0 < j.val → j.val < k → T.degree (Q a j)=2 := by
    simpa only [← SimpleGraph.card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] using bare
  obtain ⟨F,two⟩ := KotzigBarePathInterface.blocks available length Q inj adj bare'
  have upper' : l ≤ Nat.sqrt (scale n) := (Nat.sub_le _ _).trans upper
  have close' : Nat.sqrt (scale n) < l+16680 := by
    change Nat.sqrt L < l+16680
    omega
  obtain ⟨g,rain⟩ := embed (by omega) T tree retained l upper' close' lengths.2.1 lengths.2.2.1 F two
  refine ⟨g,?_⟩
  intro u v w z uv wz eq
  apply Sym2.eq_iff.mpr
  exact KotzigCoreLeaves.signed (by omega) g T.Adj (fun _ h => h.ne rfl) rain uv wz eq

end KotzigCaseBCatalogue
