import research.KotzigBarePathCompletion
import research.KotzigNearPaletteThinning
import research.KotzigPathStagePartition

/-! # A rainbow embedding from the prepared Case B bare-path family -/
namespace KotzigCaseBPrepared
open Classical Filter Topology Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigCyclicPrescribed KotzigStarCore KotzigExactRequest KotzigWalkBlocks
  KotzigThreshold KotzigBarePathCore KotzigPathDensityHierarchy KotzigPathStageCounts

def C : ℕ := 1000000000000
noncomputable def q : ℝ := 1/(100000000000000*(C:ℝ)^2)
noncomputable def eta : ℝ := q/1000

theorem embedding : ∀ᶠ n in atTop,
    ∀ (hn : 0 < n) (G : SimpleGraph (Fin (n+1))), G.IsTree →
      n/100 < (KotzigStarRemainder.retained G ((scale n)^4)).card →
    ∀ k : ℕ, k ≤ Nat.sqrt (scale n) → Nat.sqrt (scale n) < k+16680 →
      k%12=7 → 695 ∣ k →
    ∀ F : Blocks G (k+1) (n/(C*k)), (∀ z, G.degree (F.v z)=2) →
      ∃ f : Fin (n+1) ↪ Host n, KotzigCoreLeaves.Rainbow (KotzigRandomSwitcher.nd n hn) f G.Adj := by
  have q0 : 0 < q := by norm_num [q,C]
  have η0 : 0 < eta := by norm_num [eta,q,C]
  have η1 : eta ≤ 1 := by norm_num [eta,q,C]
  have ηsmall : eta ≤ 1/(C:ℝ) := by norm_num [eta,q,C]
  have β0 : (0:ℝ) < 1/(1000*(C:ℝ)) := by norm_num [C]
  filter_upwards [KotzigBarePathNearEmbedding.embed C (by norm_num [C]) q q0
      (by norm_num [q,C]) (by norm_num [q,C]),
    KotzigParentPathFinishing.whp C (by norm_num [C]) (1/9600) eta (q/2)
      (by norm_num) (by norm_num) η0 η1 ηsmall (by norm_num [C])
      (by norm_num [q,C]) (by norm_num [eta,q,C]) (1/4) (by norm_num),
    (KotzigFixedNearError.tendsto_error q (1/(1000*(C:ℝ))) q0 β0).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/4),
    KotzigPathStagePartition.chosen C (by norm_num [C]) eta η0 η1 ηsmall,
    KotzigBarePathDensity.bounds C (by norm_num [C])] with n near finish error partition bounds
  intro hn G tree retained k upper close res dvd F two
  obtain ⟨large,_,_,lower,upperDensity⟩ := bounds k upper close
  have k0 : 0 < k := by omega
  have count := partition k k0 upper close res
  let s := ⌊slackDensity (coverDensity eta)*n⌋₊
  let m₂ := smallCount s k
  let m₃ := 3*(⌊absorbFraction eta*n⌋₊/(3*k))
  let m₁ := n/(C*k)-m₂-m₃
  change m₁+m₂+m₃=n/(C*k) at count
  obtain ⟨ρ,V,D,W,g,pos,vl,dl,wl,vd,dd,nearBad⟩ := near hn G tree retained k upper close F two
  have gates := KotzigBarePathGeometry.density_gates C (by norm_num [C]) _ lower
  have d1 : (1-(1/10:ℝ))*KotzigBarePathDensity.missing n k C ≤ 1 := by
    have top : (1/(C:ℝ)) ≤ 1 := by norm_num [C]
    nlinarith only [upperDensity,top,gates.1]
  obtain ⟨σ,B,nn,keep,vl',bl,wl',vd',bd',nearThin⟩ := KotzigNearPaletteThinning.thin hn
    (G.induce (core F : Set (Fin (n+1)))) ρ pos V D W g (1/4800)
    ((1-(1/10:ℝ))*KotzigBarePathDensity.missing n k C) (3*(1/(C:ℝ))/4) (q/2)
    d1 (by norm_num [C]) gates.2.2.2.2 vl dl wl vd dd
  have finishBad := finish hn k k0 upper close res dvd σ nn (fun z => V z.1) B (fun z => W z.1)
    (by convert vl' using 1 <;> norm_num) bl wl' vd' bd'
  let Good z := Core hn (g z.1) (G.induce (core F : Set (Fin (n+1)))).Adj
    (univ \ (bitSet (V z.1) ∪ verts (W z.1))) (univ \ (bitSet (B z) ∪ rainbowPool (W z.1)))
  let Finish z := KotzigParentPathFinishing.Finishes hn m₁ m₂ m₃ k (bitSet (V z.1)) (bitSet (B z)) (W z.1)
  have nearSmall : prob σ (fun z => ¬Good z) < 1/4 := (nearThin.trans nearBad).trans_lt error
  change prob σ (fun z => ¬Finish z) < 1/4 at finishBad
  by_contra no
  have all z : ¬Good z ∨ ¬Finish z := by
    by_cases good : Good z
    · right
      intro done
      exact no (KotzigBarePathCompletion.complete F large two tree hn (by simp) count
        (bitSet (V z.1)) (bitSet (B z)) (W z.1) (g z.1) good done)
    · exact .inl good
  have norm := KotzigReservoirEnlargement.norm σ (fun z => V z.1) (fun _ => (1/4800:ℝ)) vl'
  have bound : 1 ≤ prob σ (fun z => ¬Good z)+prob σ (fun z => ¬Finish z) := by
    unfold prob
    rw [← sum_add_distrib,← norm]
    apply sum_le_sum
    intro z _
    rcases all z with h|h
    · simp only [if_pos h]
      split_ifs <;> linarith only [nn z]
    · simp only [if_pos h]
      split_ifs <;> linarith only [nn z]
  linarith only [bound,nearSmall,finishBad]

end KotzigCaseBPrepared
