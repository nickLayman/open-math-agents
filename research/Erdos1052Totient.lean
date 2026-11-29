import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Set.Finite.Basic

/-!
# A totient restriction for the odd part of an exponent in Erdős 1052

For the Left to Solve step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R1.H2,
the definition of candidates below reproduces the set in the assigned proposition.

For every candidate a = 2u with u odd, exceptional_part_dvd_totient proves that the
product of the prime factors of u congruent to 5 or 7 modulo 8, counted with
multiplicity, divides the totient of d. all_kernel_count also bounds their total
multiplicity in terms of the prime factorization of d. These restrictions leave
the other prime factors of u and the other exponent classes open.

Checked with Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace Erdos1052Exponent
open scoped BigOperators

def candidates (d k : ℕ) : Set ℕ :=
  {a : ℕ | max 5 k ≤ a ∧ a % 6 ≠ 3 ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → ¬ r ^ 2 ∣ 2 ^ a + 1) ∧
      (∀ q ∈ d.primeFactors, ¬ q ^ (d.factorization q + 1) ∣ 2 ^ a + 1) ∧
      ∃ T : Finset ℕ,
        (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
        (Odd a → 3 ∈ T ∧ ∀ p ∈ T, ¬ 3 ∣ 1 + p) ∧
        ((∀ q ∈ d.primeFactors, q % 3 = 1) → 3 ∈ T) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → r ∣ 2 ^ a + 1 → r ∈ T) ∧
        (∀ p ∈ T, ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → r ∣ 1 + p →
          r ∈ T ∧ ¬ r ^ 2 ∣ 1 + p ∧ ¬ r ∣ 2 ^ a + 1 ∧ ∀ p' ∈ T, r ∣ 1 + p' → p = p') ∧
        (∀ q ∈ d.primeFactors,
          (T.filter (fun p => q ∣ 1 + p)).card + (2 ^ a + 1).factorization q ≤ d.factorization q) ∧
        (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p)}

theorem factor_two_mod_three (fs : List Nat) (h : fs.prod % 3 = 2) :
    ∃ q ∈ fs, q % 3 = 2 := by
  induction fs with
  | nil => contradiction
  | cons q fs ih =>
    by_cases hq : q % 3 = 2
    · exact ⟨q, by simp, hq⟩
    · have hr : fs.prod % 3 = 2 := by
        rw [List.prod_cons, Nat.mul_mod] at h
        have hn : q % 3 = 0 ∨ q % 3 = 1 := by omega
        rcases hn with h₀ | h₁
        · simp [h₀] at h
        · simpa [h₁] using h
      obtain ⟨r, hm, hr⟩ := ih hr
      exact ⟨r, List.mem_cons_of_mem _ hm, hr⟩

theorem odd_power_plus {u m : Nat} : u+1 ∣ u^(2*m+1)+1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hx := Nat.dvd_mul_left_of_dvd ih (u*u)
    have hy := Nat.dvd_add hx (Nat.dvd_refl (u+1))
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left (u+1) u)).mpr
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, Nat.pow_add]
    rw [show u ^ (2*m+1) * u^2 + 1 + u*(u+1) = u*u*(u^(2*m+1)+1)+(u+1) by grind]
    exact hy

def companion (z : Nat) := 2*z*z+2*z+1

theorem divisor_seed {m u p : ℕ} (hu : Odd u) (hm : m∣u) (hs : p∣4^m+1) : p∣2^(2*u)+1 := by
  obtain ⟨w,hw⟩ := hm
  obtain ⟨j,hj⟩ := hu
  have hwodd : w%2=1 := by
    by_contra! hn
    have even : 2∣w := by omega
    have := even.trans (Nat.dvd_mul_left w m)
    omega
  apply hs.trans
  rw [hw,← Nat.mul_assoc,Nat.pow_mul, Nat.pow_mul,show w=2*(w/2)+1 by omega]
  exact odd_power_plus

theorem seed_square_minus_one {q n : ℕ} (hd : q∣4^n+1) : q∣16^n-1 := by
  have eq : 16^n-1=(4^n+1)*(4^n-1) := by
    rw [show 16=4*4 by decide,Nat.mul_pow]
    have hp : 0 < 4^n := Nat.pow_pos (by decide)
    cases he : 4^n with
    | zero => omega
    | succ x => simp only [Nat.add_one_sub_one]; grind
  rw [eq]
  exact hd.trans (Nat.dvd_mul_right _ _)

def plusFactor (z : ℕ) := companion z

def minusFactor (z : ℕ) := companion (z-1)

theorem paired (z : ℕ) (hz : 0<z) :
    plusFactor z = 2*z*z+1+2*z ∧ minusFactor z+2*z=2*z*z+1 ∧
    plusFactor z * minusFactor z = (2*z*z)^2+1 := by
  cases z with
  | zero => contradiction
  | succ t =>
    simp only [plusFactor,minusFactor,companion,Nat.add_one_sub_one]
    constructor <;> first | constructor <;> grind | grind

theorem powers5 {R : Type*} [CommRing R] (x : R) (h : x^2 = -1) (j : ℕ) :
    x^(8*j+5)=x ∧ x^(4*j+2)=-1 := by
  have h4 : x^4=1 := by rw [show 4=2*2 by decide,pow_mul,h]; simp
  have h8 : x^8=1 := by rw [show 8=4*2 by decide,pow_mul,h4]; simp
  rw [pow_add,pow_mul,h8,one_pow,one_mul,show 5=4+1 by decide,pow_add,h4,pow_one,one_mul,
      pow_add,pow_mul,h4,one_pow,one_mul,h]
  exact ⟨rfl,rfl⟩

theorem powers7 {R : Type*} [CommRing R] (x : R) (h : x^2 = -1) (j : ℕ) :
    x^(8*j+7)= -x ∧ x^(4*j+3)= -x := by
  have h4 : x^4=1 := by rw [show 4=2*2 by decide,pow_mul,h]; simp
  have h8 : x^8=1 := by rw [show 8=4*2 by decide,pow_mul,h4]; simp
  have h3 : x^3= -x := by rw [show 3=2+1 by decide,pow_add,h,pow_one,neg_one_mul]
  rw [pow_add,pow_mul,h8,one_pow,one_mul,show 7=4+3 by decide,pow_add,h4,h3,one_mul,
      pow_add,pow_mul,h4,one_pow,one_mul,h3]
  exact ⟨rfl,rfl⟩

theorem cross_algebra {R : Type*} [CommRing R] {x y D : R}
    (a : 0=x+1+y) (b : D+y*(-1)=x+1) : D=0 := by grind

theorem cross_algebra' {R : Type*} [CommRing R] {x y C : R}
    (a : 0+y=x+1) (b : C=x+1+y*(-1)) : C=0 := by grind

theorem straight_algebra {R : Type*} [CommRing R] {x y C : R}
    (sq : x^2=-1) (a : 0=x+1+y) (b : C= -x+1+y*(-x)) : C=0 := by grind

theorem straight_algebra' {R : Type*} [CommRing R] {x y D : R}
    (sq : x^2=-1) (a : 0+y=x+1) (b : D+y*(-x)= -x+1) : D=0 := by grind

theorem paired_divisibility {z h : ℕ} (hz : 0<z) (bad : h%4=2 ∨ h%4=3) :
    let x := 2*z*z
    let w := z*x^h
    if h%4=2 then plusFactor z ∣ minusFactor w ∧ minusFactor z ∣ plusFactor w
    else plusFactor z ∣ plusFactor w ∧ minusFactor z ∣ minusFactor w := by
  dsimp only
  let x := 2*z*z
  let w := z*x^h
  change (if h%4=2 then plusFactor z ∣ minusFactor w ∧ minusFactor z ∣ plusFactor w
    else plusFactor z ∣ plusFactor w ∧ minusFactor z ∣ minusFactor w)
  have hxpos : 0<x := Nat.mul_pos (Nat.mul_pos (by decide) hz) hz
  have hwpos : 0<w := Nat.mul_pos hz (Nat.pow_pos hxpos)
  have ⟨a,b,prod⟩ := paired z hz
  have ⟨c,d,_⟩ := paired w hwpos
  have ux : 2*w*w=x^(2*h+1) := by
    rw [Nat.pow_succ,show 2*h=h+h by omega,Nat.pow_add]
    dsimp [w,x]; grind
  rw [ux] at c d
  have vy : 2*w=(2*z)*x^h := by dsimp [w]; grind
  rw [vy] at c d
  have root (n : ℕ) (hn : n∣x^2+1) : (x : ZMod n)^2 = -1 := by
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hn
    push_cast at he
    grind
  have ha := root (plusFactor z) (prod ▸ Nat.dvd_mul_right _ _)
  have hb := root (minusFactor z) (prod ▸ Nat.dvd_mul_left _ _)
  have data (n : ℕ) :
      (plusFactor z : ZMod n) = (x : ZMod n)+1+(2*z : ℕ) ∧
      (minusFactor z : ZMod n)+(2*z : ℕ)=(x : ZMod n)+1 ∧
      (plusFactor w : ZMod n)=(x : ZMod n)^(2*h+1)+1+(2*z : ℕ)*(x : ZMod n)^h ∧
      (minusFactor w : ZMod n)+(2*z : ℕ)*(x : ZMod n)^h=(x : ZMod n)^(2*h+1)+1 := by
    exact ⟨by exact_mod_cast congrArg (fun k : ℕ => (k : ZMod n)) a,
      by exact_mod_cast congrArg (fun k : ℕ => (k : ZMod n)) b,
      by exact_mod_cast congrArg (fun k : ℕ => (k : ZMod n)) c,
      by exact_mod_cast congrArg (fun k : ℕ => (k : ZMod n)) d⟩
  have da := data (plusFactor z)
  have db := data (minusFactor z)
  simp only [ZMod.natCast_self] at da db
  rcases bad with e|e
  · rw [if_pos e]
    have hs : h=4*(h/4)+2 := by omega
    have hn : 2*h+1=8*(h/4)+5 := by omega
    have pa := powers5 _ ha (h/4)
    have pb := powers5 _ hb (h/4)
    rw [← hs,← hn] at pa pb
    rw [pa.1,pa.2] at da
    rw [pb.1,pb.2] at db
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp (cross_algebra da.1 da.2.2.2),
      (ZMod.natCast_eq_zero_iff _ _).mp (cross_algebra' db.2.1 db.2.2.1)⟩
  · rw [if_neg (show h%4≠2 by omega)]
    have hs : h=4*(h/4)+3 := by omega
    have hn : 2*h+1=8*(h/4)+7 := by omega
    have pa := powers7 _ ha (h/4)
    have pb := powers7 _ hb (h/4)
    rw [← hs,← hn] at pa pb
    rw [pa.1,pa.2] at da
    rw [pb.1,pb.2] at db
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp (straight_algebra ha da.1 da.2.2.1),
      (ZMod.natCast_eq_zero_iff _ _).mp (straight_algebra' hb db.2.1 db.2.2.2)⟩

theorem pair_residues {z : ℕ} (h0 : 0<z) (h3 : z%3≠0) :
    (2*z*z)%3=2 ∧ (plusFactor z)%3=(2*z)%3 ∧ (minusFactor z)%3=z%3 := by
  have ⟨ha,hb,_⟩ := paired z h0
  have hx : (2*z*z)%3=2 := by
    rcases (show z%3=1 ∨ z%3=2 by omega) with e|e <;>
      rw [Nat.mul_mod (2*z) z, Nat.mul_mod 2 z, e]
  constructor
  · exact hx
  constructor
  · omega
  · omega

theorem residue_quotient {a b l : ℕ} (h : b=a*l) (hb : b%3≠0) (hd : a%3 ≠ b%3) :
    l%3=2 := by
  have he : b%3=(a%3*(l%3))%3 := by rw [h,Nat.mul_mod]
  by_contra! hn
  rcases (show l%3=0 ∨ l%3=1 by omega) with e|e <;> simp [e] at he <;> omega

theorem companion_growth (v n : ℕ) (hv : Odd v) (hn : n%8=5 ∨ n%8=7) :
    ∃ L R : ℕ, 4^(v*n)+1=(4^v+1)*L*R ∧ L%3=2 ∧ R%3=2 := by
  obtain ⟨m,hm⟩ := hv
  let z := 2^m
  let x := 2*z*z
  let h := n/2
  let w := z*x^h
  have en : n=2*h+1 := by dsimp [h]; omega
  have hz : 0<z := Nat.two_pow_pos _
  have hx : x=2^v := by rw [hm,pow_add,pow_one,show 2*m=m+m by omega,pow_add]; dsimp [x,z]; grind
  have hw : 0<w := Nat.mul_pos hz (Nat.pow_pos (hx ▸ Nat.two_pow_pos _))
  have nz : z%3≠0 := by
    intro hh
    have hd : 3∣2^m := Nat.dvd_of_mod_eq_zero hh
    exact (show ¬3∣2 by decide) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow hd)
  have ⟨xr,ar,br⟩ := pair_residues hz nz
  change x%3=2 at xr
  have sq : x^2%3=1 := by rw [Nat.pow_mod,xr]
  have evenpow (j : ℕ) : x^(2*j)%3=1 := by rw [Nat.pow_mul,Nat.pow_mod,sq,one_pow]; decide
  have baseProd : plusFactor z * minusFactor z = 4^v+1 := by
    rw [(paired z hz).2.2]; change x^2+1=_; rw [hx,pow_two,← mul_pow]; rfl
  have wX : 2*w*w=x^n := by
    rw [en,Nat.pow_succ,show 2*h=h+h by omega,Nat.pow_add]
    dsimp [w,x]; grind
  have topProd : plusFactor w * minusFactor w = 4^(v*n)+1 := by
    rw [(paired w hw).2.2,wX,hx,← pow_mul (2:ℕ) v n,pow_two,← mul_pow]; rfl
  have hbad : h%4=2 ∨ h%4=3 := by dsimp [h]; omega
  have step := paired_divisibility hz hbad
  change (if h%4=2 then plusFactor z ∣ minusFactor w ∧ minusFactor z ∣ plusFactor w
    else plusFactor z ∣ plusFactor w ∧ minusFactor z ∣ minusFactor w) at step
  rcases hbad with h2|h3
  · rw [if_pos h2] at step
    have er : x^h%3=1 := by have e := evenpow (h/2); rwa [show 2*(h/2)=h by omega] at e
    have wr : w%3=z%3 := by dsimp [w]; rw [Nat.mul_mod,er]; simp
    have ⟨_,cr,dr⟩ := pair_residues hw (by omega)
    obtain ⟨L,hL⟩ := step.1
    obtain ⟨R,hR⟩ := step.2
    refine ⟨L,R,?_,residue_quotient hL (by omega) (by omega),residue_quotient hR (by omega) (by omega)⟩
    rw [← baseProd,← topProd,hL,hR]; grind
  · rw [if_neg (show h%4≠2 by omega)] at step
    have er : x^h%3=2 := by
      nth_rw 1 [show h=2*(h/2)+1 by omega]
      rw [Nat.pow_succ,Nat.mul_mod,evenpow,xr]
    have wr : w%3=(2*z)%3 := by dsimp [w]; rw [Nat.mul_mod,er,Nat.mul_mod 2 z]; grind
    have ⟨_,cr,dr⟩ := pair_residues hw (by omega)
    obtain ⟨L,hL⟩ := step.1
    obtain ⟨R,hR⟩ := step.2
    refine ⟨L,R,?_,residue_quotient hL (by omega) (by omega),residue_quotient hR (by omega) (by omega)⟩
    rw [← baseProd,← topProd,hL,hR]; grind

def badCount (n : ℕ) :=
  n.primeFactorsList.countP (fun p => decide (p≠2 ∧ p%3=2))

theorem badCount_mul {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    badCount (x*y)=badCount x+badCount y := by
  unfold badCount
  rw [(Nat.perm_primeFactorsList_mul hx.ne' hy.ne').countP_eq _, List.countP_append]

theorem badCount_le_of_dvd {m n : ℕ} (h : m∣n) (hn : 0<n) : badCount m ≤ badCount n := by
  obtain ⟨k,rfl⟩ := h
  have hm : 0<m := Nat.pos_of_mul_pos_right hn
  have hk : 0<k := Nat.pos_of_mul_pos_left hn
  rw [badCount_mul hm hk]
  omega

theorem full_seed_budget {a d k : ℕ} (ha : a ∈ candidates d k) (hpos : 0<d)
    (hd : ¬3∣d) : badCount (2^a+1) ≤ badCount d+1 := by
  obtain ⟨_,_,_,_,T,pr,_,_,_,close,_,bal⟩ := ha
  let bad (p : ℕ) := p≠2 ∧ p%3=2
  have uniq : (T.filter bad).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp r hr
    obtain ⟨hpT,_,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hrT,_,hr3⟩ := Finset.mem_filter.mp hr
    exact (close p hpT 3 (by decide) (by decide) hd (by omega)).2.2.2 r hrT (by omega)
  have prodcount (S : Finset ℕ) (hS : S⊆T) :
      0 < (∏ p ∈ S,p) ∧ badCount (∏ p ∈ S,p)=(S.filter bad).card := by
    induction S using Finset.induction_on with
    | empty => simp [badCount]
    | @insert p S hn ih =>
      have hp := (pr p (hS (Finset.mem_insert_self p S))).1
      obtain ⟨pos,cnt⟩ := ih (fun q h => hS (Finset.mem_insert_of_mem h))
      rw [Finset.prod_insert hn]
      refine ⟨Nat.mul_pos hp.pos pos,?_⟩
      rw [badCount_mul hp.pos pos,cnt]
      have nf : p ∉ S.filter bad := fun h => hn (Finset.mem_filter.mp h).1
      by_cases e : bad p
      · simp [badCount,Nat.primeFactorsList_prime hp,Finset.filter_insert,e,nf,bad] at *
        omega
      · simp [badCount,Nat.primeFactorsList_prime hp,Finset.filter_insert,e]
        simp [bad] at e
        grind
  have ⟨pos,cnt⟩ := prodcount T (fun _ h => h)
  have two (e : ℕ) : badCount (2^e)=0 := by
    induction e with
    | zero => simp [badCount]
    | succ e ih =>
      rw [Nat.pow_succ,badCount_mul (Nat.two_pow_pos _) (by decide),ih]
      simp [badCount,Nat.primeFactorsList_prime Nat.prime_two]
  have divides : 2^a+1 ∣ 2^(a+1-k)*d*(∏ p ∈ T,p) := bal ▸ Nat.dvd_mul_right _ _
  have pd := Nat.mul_pos (Nat.two_pow_pos (a+1-k)) hpos
  have h := badCount_le_of_dvd divides (Nat.mul_pos pd pos)
  rw [badCount_mul pd pos,badCount_mul (Nat.two_pow_pos _) hpos,two,cnt] at h
  omega

theorem badCount_pos {n : ℕ} (hr : n%3=2) (odd : Odd n) : 0<badCount n := by
  have hn : n≠0 := by omega
  obtain ⟨q,hq,h3⟩ := factor_two_mod_three n.primeFactorsList (by rwa [Nat.prod_primeFactorsList hn])
  have hq2 : q≠2 := by
    rintro rfl
    exact odd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactorsList hq)
  exact List.countP_pos_iff.mpr ⟨q,hq,by simp [hq2,h3]⟩

def exceptional (m : ℕ) : Bool := decide (m%8=5 ∨ m%8=7)

theorem odd_product (xs : List ℕ) (ho : ∀ p ∈ xs, Odd p) : Odd xs.prod := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons p xs ih => exact (ho p (by simp)).mul (ih (fun r h => ho r (List.mem_cons_of_mem _ h)))

theorem exceptional_list_bound (factors : List ℕ) (ho : ∀ p ∈ factors, Odd p) :
    1+2*factors.countP exceptional ≤ badCount (4^factors.prod+1) := by
  induction factors with
  | nil =>
    change 1 ≤ badCount 5
    exact badCount_pos (by decide) ⟨2,rfl⟩
  | cons p ps ih =>
    have hp := ho p (by simp)
    have ht (r) (hr : r ∈ ps) := ho r (List.mem_cons_of_mem _ hr)
    have ind := ih ht
    have oddprod : Odd ps.prod := odd_product _ ht
    have seedOdd : Odd (4^(ps.prod*p)+1 : ℕ) := by
      have hne : ps.prod*p ≠ 0 := by
        obtain ⟨i,hi⟩ := oddprod
        obtain ⟨j,hj⟩ := hp
        exact Nat.mul_ne_zero (by omega) (by omega)
      exact ((show Even (4:ℕ) from ⟨2,rfl⟩).pow_of_ne_zero hne).add_one
    rw [List.prod_cons,Nat.mul_comm p ps.prod]
    by_cases e : p%8=5 ∨ p%8=7
    · obtain ⟨L,R,eq,lmod,rmod⟩ := companion_growth ps.prod p oddprod e
      have oddmul : Odd ((4^ps.prod+1)*L*R) := eq ▸ seedOdd
      have lodd : Odd L := (Nat.odd_mul.mp (Nat.odd_mul.mp oddmul).1).2
      have rodd := (Nat.odd_mul.mp oddmul).2
      have lpos : 0<L := by omega
      have rpos : 0<R := by omega
      rw [eq,badCount_mul (Nat.mul_pos (Nat.succ_pos _) lpos) rpos,
        badCount_mul (Nat.succ_pos _) lpos]
      have hl := badCount_pos lmod lodd
      have hr := badCount_pos rmod rodd
      simp only [List.countP_cons]; simp [exceptional,e] at ind ⊢
      omega
    · have hd : 4^ps.prod+1 ∣ 4^(ps.prod*p)+1 := by
        obtain ⟨j,h⟩ := hp
        rw [Nat.pow_mul,h]
        exact odd_power_plus
      have mono := badCount_le_of_dvd hd (Nat.succ_pos _)
      simpa [List.countP_cons,exceptional,e] using ind.trans mono

theorem all_kernel_count {a d k u : ℕ} (ha : a ∈ candidates d k) (hpos : 0<d)
    (hd : ¬3∣d) (he : a=2*u) (hu : Odd u) :
    2*u.primeFactorsList.countP exceptional ≤ badCount d := by
  have hun : u≠0 := by obtain ⟨i,h⟩ := hu; omega
  have odd : ∀ p ∈ u.primeFactorsList, Odd p := by
    intro p hr
    exact (Nat.prime_of_mem_primeFactorsList hr).odd_of_ne_two
      (fun h => hu.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactorsList hr))
  have ib := exceptional_list_bound _ odd
  rw [Nat.prod_primeFactorsList hun] at ib
  have hb := full_seed_budget ha hpos hd
  rw [he,Nat.pow_mul] at hb
  change badCount (4^u+1) ≤ badCount d+1 at hb
  omega

def oddQuot (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => oddQuot x j + x^(2*j+1)*(x-1)

theorem oddQuot_identity {x : ℕ} (hx : 0<x) (j : ℕ) :
    (x+1)*oddQuot x j=x^(2*j+1)+1 := by
  induction j with
  | zero => simp [oddQuot]
  | succ j ih =>
    rw [oddQuot,Nat.mul_add,ih,show 2*(j+1)+1=(2*j+1)+2 by omega,Nat.pow_add]
    cases x with
    | zero => contradiction
    | succ x => simp only [Nat.add_one_sub_one]; grind

theorem oddQuot_cast {q x : ℕ} (hx : 0<x) (hd : q∣x+1) (j : ℕ) :
    (oddQuot x j : ZMod q) = (2*j+1 : ℕ) := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have hneg : (x : ZMod q)= -1 := by grind
  have hxm : ((x-1 : ℕ) : ZMod q) = -2 := by
    have eq := congrArg (fun i : ℕ => (i : ZMod q)) (Nat.sub_add_cancel (show 1≤x by omega))
    push_cast at eq
    grind
  induction j with
  | zero => simp [oddQuot]
  | succ j ih =>
    have pow : (x : ZMod q)^(2*j+1) = -1 := by rw [hneg,pow_add,pow_mul]; simp
    simp only [oddQuot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_succ] at ih ⊢
    rw [ih,pow,hxm]
    grind

theorem shared_quotient_divides_exponent {q x j y : ℕ} (hx : 0<x) (hb : q∣x+1)
    (hy : x^(2*j+1)+1=(x+1)*y) (hqy : q∣y) : q ∣ 2*j+1 := by
  have h := (oddQuot_identity hx j).trans hy
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos x) h
  have cast := oddQuot_cast hx hb j
  rw [eq,(ZMod.natCast_eq_zero_iff _ _).mpr hqy] at cast
  exact (ZMod.natCast_eq_zero_iff _ _).mp cast.symm

theorem quotient_supplier {a d k u v p : ℕ} (ha : a ∈ candidates d k)
    (hd : ¬3∣d) (he : a=2*u) (hu : Odd u) (hv : Odd v)
    (div : v*p∣u) (exc : p%8=5 ∨ p%8=7) :
    ∃ q : ℕ, q.Prime ∧ q∣d ∧ q%3=2 ∧ q∣4^(v*p)+1 ∧ (q∣4^v+1 → q∣p) := by
  obtain ⟨L,R,eq,hl,hr⟩ := companion_growth v p hv exc
  have src : 4^(v*p)+1∣2^a+1 := he ▸ divisor_seed hu div (Nat.dvd_refl _)
  have qdiv (q) (h : q∣L*R) : q∣4^(v*p)+1 := by
    rw [eq,Nat.mul_assoc]
    exact h.trans (Nat.dvd_mul_left _ _)
  have shared (q) (h : q∣L*R) (hbase : q∣4^v+1) : q∣p := by
    have pe : 2*(p/2)+1=p := by omega
    have top : (4^v)^(2*(p/2)+1)+1=(4^v+1)*(L*R) := by rw [pe,← Nat.pow_mul,eq,Nat.mul_assoc]
    exact pe ▸ shared_quotient_divides_exponent (Nat.pow_pos (by decide)) hbase top h
  have choose (n : ℕ) (h : n%3=2) : ∃ q, Nat.Prime q ∧ q∣n ∧ q%3=2 := by
    obtain ⟨q,hq,hr⟩ := factor_two_mod_three n.primeFactorsList (by rwa [Nat.prod_primeFactorsList (by omega)])
    exact ⟨q,Nat.prime_of_mem_primeFactorsList hq,Nat.dvd_of_mem_primeFactorsList hq,hr⟩
  obtain ⟨l,lp,ld,l3⟩ := choose L hl
  obtain ⟨r,rp,rd,r3⟩ := choose R hr
  have hL := ld.trans (Nat.dvd_mul_right L R)
  have hR := rd.trans (Nat.dvd_mul_left R L)
  by_cases dl : l∣d
  · exact ⟨l,lp,dl,l3,qdiv _ hL,shared _ hL⟩
  by_cases dr : r∣d
  · exact ⟨r,rp,dr,r3,qdiv _ hR,shared _ hR⟩
  obtain ⟨hka,_,sfree,_,T,_,_,_,cover,close,_,_⟩ := ha
  have two : 2∣2^a := dvd_pow_self _ (by have := (Nat.le_max_left 5 k).trans hka; omega)
  have n2 (q : ℕ) (h : q∣L*R) : q≠2 := by
    have := (qdiv _ h).trans src
    rintro rfl
    omega
  have lm := cover l lp (n2 _ hL) dl ((qdiv _ hL).trans src)
  have rm := cover r rp (n2 _ hR) dr ((qdiv _ hR).trans src)
  have equal := (close l lm 3 (by decide) (by decide) hd (by omega)).2.2.2 r rm (by omega)
  subst r
  have square : l^2∣4^(v*p)+1 := by
    obtain ⟨j,hj⟩ := ld
    obtain ⟨i,hi⟩ := rd
    exact ⟨(4^v+1)*j*i,by rw [eq,hj,hi]; grind⟩
  exact False.elim (sfree l lp (n2 l hL) dl (square.trans src))

theorem five_lift (e : ℕ) : 5^(e+1)∣4^(5^e)+1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    let x : ℕ := 4^(5^e)
    have hx : 0<x := Nat.pow_pos (by decide)
    have hd : 5∣x+1 := (dvd_pow_self 5 (by omega : e+1≠0)).trans ih
    have hc := oddQuot_cast hx hd 2
    have h5 : 5∣oddQuot x 2 := (ZMod.natCast_eq_zero_iff _ _).mp
      (hc.trans (show (((2*2+1 : ℕ) : ZMod 5))=0 from ZMod.natCast_self 5))
    have h := Nat.mul_dvd_mul ih h5
    change 5^(e+1)*5∣(x+1)*oddQuot x 2 at h
    rw [oddQuot_identity hx 2] at h
    change 5^(e+1)*5∣x^5+1 at h
    change 5^(e+1+1)∣4^(5^(e+1))+1
    rw [pow_succ (5:ℕ) (e+1),pow_succ (5:ℕ) e,Nat.pow_mul]
    exact h

theorem five_power_in_kernel {a d k u e : ℕ} (ha : a ∈ candidates d k) (hpos : 0<d)
    (he : a=2*u) (hu : Odd u) (hpu : 5^(e+1)∣u) : 5^(e+2)∣d := by
  have seed : 5^(e+2)∣2^a+1 := he ▸ divisor_seed hu hpu (five_lift (e+1))
  obtain ⟨_,_,hsq,hcap,_⟩ := ha
  have hp : Nat.Prime 5 := by decide
  by_cases hd : 5∣d
  · have cap := hcap 5 (Nat.mem_primeFactors.mpr ⟨hp,hd,hpos.ne'⟩)
    apply (hp.pow_dvd_iff_le_factorization hpos.ne').mpr
    by_contra! h
    exact cap ((pow_dvd_pow _ (show d.factorization 5 + 1 ≤ e+2 by omega)).trans seed)
  · exact False.elim (hsq 5 hp (by decide) hd ((pow_dvd_pow _ (show 2≤e+2 by omega)).trans seed))

theorem sixteen_fermat {q : ℕ} (hp : q.Prime) (co : Nat.Coprime 16 q) : q∣16^(q-1)-1 := by
  let _ : NeZero q := ⟨hp.ne_zero⟩
  let x := ZMod.unitOfCoprime 16 co
  have h := pow_card_eq_one (x:=x)
  rw [ZMod.card_units_eq_totient,Nat.totient_prime hp] at h
  have cast := congrArg (fun t : (ZMod q)ˣ => (t : ZMod q)) h
  simp only [Units.val_pow_eq_pow_val,Units.val_one,x,ZMod.coe_unitOfCoprime] at cast
  have modEq : Nat.ModEq q (16^(q-1)) 1 := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_pow,Nat.cast_one] using cast
  exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq modEq)

def exceptionalPart (u : ℕ) := (u.primeFactorsList.filter exceptional).prod

theorem not_kernel_gap {q : ℕ} (hp : q.Prime) (hr : q%3=2) (h5 : q≠5) : ¬q∣15 := by
  intro h
  rcases hp.dvd_mul.mp (show q∣3*5 from h) with hd|hd
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hd
    omega
  · exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)

theorem primitive_power_witness {a d k u p : ℕ} (ha : a ∈ candidates d k)
    (hd : ¬3∣d) (he : a=2*u) (hu : Odd u) (hp : p.Prime)
    (h5 : p≠5) (exc : p%8=5 ∨ p%8=7) (e : ℕ) (hpu : p^(e+1)∣u) :
    ∃ q : ℕ, q.Prime ∧ q∣d ∧ q%3=2 ∧ q∣4^(p^(e+1))+1 ∧ ¬q∣4^(p^e)+1 ∧ p^(e+1)∣q-1 := by
  have podd : Odd p := hp.odd_of_ne_two (by omega)
  have div : p^e*p∣u := by simpa [pow_succ] using hpu
  obtain ⟨q,hq,hqd,hr,hs,shared⟩ := quotient_supplier ha hd he hu podd.pow div exc
  rw [← pow_succ] at hs
  have hq2 : q≠2 := by
    rintro rfl
    have two : 2∣4^(p^(e+1)) := (show 2∣4 by decide).trans (dvd_pow_self _ (pow_ne_zero _ hp.ne_zero))
    omega
  have hq5 : q≠5 := by
    rintro rfl
    obtain ⟨j,hj⟩ := (podd.pow : Odd (p^e))
    have seed : 5∣4^(p^e)+1 := by rw [hj]; exact odd_power_plus
    exact h5 (((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (shared seed)).symm)
  have co : Nat.Coprime 16 q := ((Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm).pow_left 4
  have fermat : q∣16^(q-1)-1 := sixteen_fermat hq co
  have both := Nat.dvd_gcd (seed_square_minus_one hs) fermat
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at both
  have qp : q ≠ p := by
    rintro rfl
    have pn : ¬q∣q-1 := fun h => by
      have := Nat.le_of_dvd (show 0<q-1 by have := hq.two_le; omega) h
      omega
    have cop := (hq.coprime_iff_not_dvd.mpr pn).pow_left (e+1)
    rw [cop.gcd_eq_one] at both
    exact not_kernel_gap hq hr hq5 both
  refine ⟨q,hq,hqd,hr,hs,fun h => qp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (shared h)),?_⟩
  by_contra hn
  let g := Nat.gcd (p^(e+1)) (q-1)
  obtain ⟨j,hj,eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^(e+1)) (q-1))
  have hjlt : j≤e := by
    by_contra! gt
    have dvd := Nat.gcd_dvd_right (p^(e+1)) (q-1)
    rw [eq,show j=e+1 by omega] at dvd
    exact hn dvd
  have gg : g∣p^e := by dsimp [g]; rw [eq]; exact pow_dvd_pow _ hjlt
  have mdiv : 16^g-1∣16^(p^e)-1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.pow_sub_one_mod_pow_sub_one,Nat.mod_eq_zero_of_dvd gg]; decide
  have qdiv := both.trans mdiv
  let x : ℕ := 4^(p^e)
  have xpos : 0<x := Nat.pow_pos (by decide)
  have diff : 16^(p^e)-1=(x+1)*(x-1) := by
    rw [show 16=4*4 by decide,Nat.mul_pow]
    change x*x-1=_
    cases x with
    | zero => omega
    | succ y => simp only [Nat.add_one_sub_one]; grind
  rw [diff] at qdiv
  rcases hq.dvd_mul.mp qdiv with plus|minus
  · exact qp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (shared plus))
  · have cast := (ZMod.natCast_eq_zero_iff _ _).mpr minus
    have eqx : (x : ZMod q)=1 := by
      have ex := congrArg (fun n : ℕ => (n : ZMod q)) (Nat.sub_add_cancel (show 1≤x by omega))
      push_cast at ex
      grind
    have castseed := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    rw [pow_succ,Nat.pow_mul] at castseed
    change ((x^p+1 : ℕ) : ZMod q)=0 at castseed
    push_cast at castseed
    rw [eqx,one_pow] at castseed
    have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by rw [Nat.cast_ofNat]; exact (one_add_one_eq_two (R:=ZMod q)).symm.trans castseed)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)

theorem primitive_power_supplier {a d k u p : ℕ} (ha : a ∈ candidates d k)
    (hd : ¬3∣d) (he : a=2*u) (hu : Odd u) (hp : p.Prime)
    (h5 : p≠5) (exc : p%8=5 ∨ p%8=7) (e : ℕ) (hpu : p^(e+1)∣u) :
    ∃ q : ℕ, q.Prime ∧ q∣d ∧ q%3=2 ∧ p^(e+1)∣q-1 := by
  obtain ⟨q,hq,hqd,hr,_,_,h⟩ := primitive_power_witness ha hd he hu hp h5 exc e hpu
  exact ⟨q,hq,hqd,hr,h⟩

theorem exceptional_part_dvd_totient {a d k u : ℕ} (ha : a ∈ candidates d k)
    (hpos : 0<d) (hd : ¬3∣d) (he : a=2*u) (hu : Odd u) :
    exceptionalPart u ∣ d.totient := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k' hp hpow
  cases k' with
  | zero => simp
  | succ e =>
    have hun : u≠0 := by obtain ⟨j,h⟩ := hu; omega
    have sub := (List.filter_sublist (p:=exceptional) (l:=u.primeFactorsList)).prod_dvd_prod
    rw [Nat.prod_primeFactorsList hun] at sub
    have hpu := hpow.trans sub
    have pd := (dvd_pow_self _ (Nat.succ_ne_zero e)).trans hpow
    have mem : p ∈ u.primeFactorsList.filter exceptional :=
      mem_list_primes_of_dvd_prod hp.prime
        (fun r h => (Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp h).1).prime) pd
    have exc := of_decide_eq_true (List.mem_filter.mp mem).2
    by_cases h5 : p=5
    · subst p
      have hi := Nat.totient_dvd_of_dvd (five_power_in_kernel ha hpos he hu hpu)
      rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)] at hi
      exact (Nat.dvd_mul_right _ _).trans hi
    · obtain ⟨q,hq,hqd,_,h⟩ := primitive_power_supplier ha hd he hu hp h5 exc e hpu
      exact h.trans ((Nat.totient_prime hq) ▸ Nat.totient_dvd_of_dvd hqd)

end Erdos1052Exponent

#print axioms Erdos1052Exponent.all_kernel_count
#print axioms Erdos1052Exponent.exceptional_part_dvd_totient
