import research.KotzigPathParameters

/-! # Finite rounding bounds for the small-cover and absorbing path counts -/
namespace KotzigPathStageCounts

def smallCount (s k : ℕ) : ℕ := (5*s+k-1)/k

theorem small_counts (s k : ℕ) (large : 24 ≤ k) (slack : k ≤ s) (res : k%12=7) :
    let m := smallCount s k
    5*s ≤ m*k ∧ m*k ≤ 6*s ∧ m ≤ s ∧
      s ≤ m*((k-3)/4) ∧ m*((k-3)/4+1) ≤ 2*s := by
  intro m
  have k0 : 0 < k := by omega
  have size : 5*s+k-1+1=5*s+k := by omega
  have rem := Nat.mod_lt (5*s+k-1) k0
  have eq := Nat.div_add_mod (5*s+k-1) k
  change k*m+(5*s+k-1)%k=5*s+k-1 at eq
  have lo : 5*s ≤ m*k := by nlinarith only [eq,rem,size]
  have hi : m*k ≤ 6*s := by nlinarith only [eq,size,slack,Nat.zero_le ((5*s+k-1)%k)]
  have small : 3*m ≤ s := by nlinarith only [hi,large]
  have len : 4*((k-3)/4)+3=k := by omega
  have count : 4*(m*((k-3)/4))+3*m=m*k := by
    calc
      _ = m*(4*((k-3)/4)+3) := by ring
      _ = _ := congrArg (m*·) len
  have more : 4*(m*((k-3)/4+1))=m*k+m := by nlinarith only [count]
  exact ⟨lo,hi,by omega,by omega,by omega⟩

theorem leftover (B s k : ℕ) (large : 24 ≤ k) (slack : k ≤ s) (res : k%12=7)
    (palette : 5*s ≤ B) :
    let m := smallCount s k
    let t := B+s-m*k
    B+s=m*k+t ∧ t ≤ B ∧ B-5*s ≤ t ∧ t ≤ B-4*s := by
  intro m t
  obtain ⟨lo,hi,_⟩ := small_counts s k large slack res
  change 5*s ≤ m*k at lo
  change m*k ≤ 6*s at hi
  dsimp [t]
  omega

/-- The full absorber deletion budget costs at most four times its total
path length. This bounds the budget without any real-valued rounding. -/
theorem absorber_budget (m r h : ℕ) (pieces : m*(r+1)=3*h) :
    m*(r+2)+4*h+2194*(3*h) ≤ 4*(m*(695*(r+1))) := by
  have count : m ≤ 3*h := by nlinarith only [pieces]
  have longer : m*(r+2)=3*h+m := by nlinarith only [pieces]
  have total : m*(695*(r+1))=2085*h := by nlinarith only [pieces]
  omega

theorem absorber_rounding (B k : ℕ) (k0 : 0 < k) :
    let m := 3*(B/(3*k))
    m*k ≤ B ∧ B < m*k+3*k ∧ 3 ∣ m := by
  intro m
  have eq := Nat.div_add_mod B (3*k)
  have rem := Nat.mod_lt B (by omega : 0 < 3*k)
  have same : (3*k)*(B/(3*k))=m*k := by dsimp [m]; ring
  rw [same] at eq
  exact ⟨by omega,by omega,dvd_mul_right 3 _⟩

end KotzigPathStageCounts
