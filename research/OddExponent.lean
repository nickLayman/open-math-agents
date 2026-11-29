import Erdos1052Totient

namespace Erdos1052Exponent

/-- Odd cofactors preserve the plus-one divisibility of the seed. -/
theorem odd_seed_lifts {a m : ℕ} (ha : Odd a) (hm : m∣a) : 2^m+1∣2^a+1 := by
  obtain ⟨w,h⟩ := hm
  have oddw := (Nat.odd_mul.mp (h ▸ ha)).2
  obtain ⟨j,hj⟩ := oddw
  rw [h,hj,Nat.pow_mul]
  exact odd_power_plus

/-- A prime from each residue-2 quotient has to occur in the kernel. -/
theorem odd_quotient_supplier {a d k v p : ℕ} (ha : a ∈ candidates d k)
    (odd : Odd a) (hv : Odd v) (hp : Odd p) (hr : p%3=2) (div : v*p∣a) :
    ∃ q : ℕ, q.Prime ∧ q∣d ∧ q%3=2 ∧ q∣2^(v*p)+1 ∧ (q∣2^v+1 → q∣p) := by
  obtain ⟨j,hj⟩ := hp
  have x3 : 3∣2^v+1 := by
    obtain ⟨i,hi⟩ := hv
    rw [hi]
    exact odd_power_plus
  let y := oddQuot (2^v) j
  have yc := oddQuot_cast (Nat.two_pow_pos v) x3 j
  have res : y%3=2 := by
    rw [← hj] at yc
    have modEq := (ZMod.natCast_eq_natCast_iff _ _ _).mp yc
    exact Eq.trans (show y%3=p%3 from modEq) hr
  obtain ⟨q,hq,hres⟩ := factor_two_mod_three y.primeFactorsList
    (by rwa [Nat.prod_primeFactorsList (by omega)])
  have prime := Nat.prime_of_mem_primeFactorsList hq
  have qy := Nat.dvd_of_mem_primeFactorsList hq
  have fac : 2^(v*p)+1=(2^v+1)*y := by rw [Nat.pow_mul,hj]; exact (oddQuot_identity (Nat.two_pow_pos _) _).symm
  have src : q∣2^(v*p)+1 := fac ▸ qy.trans (Nat.dvd_mul_left y _)
  have qa := src.trans (odd_seed_lifts odd div)
  obtain ⟨hka,_,_,_,T,_,forbid,_,cover,_,_,_⟩ := ha
  have two : 2∣2^a := dvd_pow_self _ (by have := (Nat.le_max_left 5 k).trans hka; omega)
  have q2 : q≠2 := by rintro rfl; omega
  refine ⟨q,prime,?_,hres,src,?_⟩
  · by_contra nd
    exact (forbid odd).2 q (cover q prime q2 nd qa) (by omega)
  · intro hbase
    rw [hj]
    exact shared_quotient_divides_exponent (Nat.two_pow_pos v) hbase
      (oddQuot_identity (Nat.two_pow_pos v) j).symm qy

theorem odd_prime_power_supplier {a d k p : ℕ} (ha : a ∈ candidates d k)
    (hao : Odd a) (hp : p.Prime) (hrp : p%3=2) (e : ℕ) (div : p^(e+1)∣a) :
    ∃ q : ℕ, q.Prime ∧ q∣d ∧ q%3=2 ∧ q∣2^(p^(e+1))+1 ∧ ¬q∣2^(p^e)+1 ∧ p^(e+1)∣q-1 := by
  have pd := (dvd_pow_self _ (Nat.succ_ne_zero e)).trans div
  have podd := hp.odd_of_ne_two (fun h => hao.not_two_dvd_nat (h ▸ pd))
  obtain ⟨q,hq,hqd,hr,hs,shared⟩ := odd_quotient_supplier ha hao podd.pow podd hrp (by simpa [pow_succ] using div)
  rw [← pow_succ] at hs
  have hq2 : q≠2 := by
    rintro rfl
    have two : 2∣2^(p^(e+1)) := dvd_pow_self _ (pow_ne_zero _ hp.ne_zero)
    omega
  have co : Nat.Coprime 4 q := ((Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm).pow_left 2
  have fermat : q∣4^(q-1)-1 := by
    let _ : NeZero q := ⟨hq.ne_zero⟩
    let z := ZMod.unitOfCoprime 4 co
    have h := pow_card_eq_one (x:=z)
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hq] at h
    have cast := congrArg (fun t : (ZMod q)ˣ => (t : ZMod q)) h
    simp only [Units.val_pow_eq_pow_val,Units.val_one,z,ZMod.coe_unitOfCoprime] at cast
    have eq : Nat.ModEq q (4^(q-1)) 1 := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa only [Nat.cast_pow,Nat.cast_one] using cast
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq)
  have square_seed {n : ℕ} (h : q∣2^n+1) : q∣4^n-1 := by
    have eq : 4^n-1=(2^n+1)*(2^n-1) := by
      rw [show 4=2*2 by decide,Nat.mul_pow]
      have := Nat.two_pow_pos n
      cases he : 2^n with
      | zero => omega
      | succ j => simp only [Nat.add_one_sub_one]; grind
    rw [eq]; exact h.trans (Nat.dvd_mul_right _ _)
  have both := Nat.dvd_gcd (square_seed hs) fermat
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at both
  have qp : q ≠ p := by
    rintro rfl
    have pn : ¬q∣q-1 := fun h => by
      have := Nat.le_of_dvd (show 0<q-1 by have := hq.two_le; omega) h
      omega
    have cop := (hq.coprime_iff_not_dvd.mpr pn).pow_left (e+1)
    rw [cop.gcd_eq_one] at both
    exact (show ¬q∣3 from fun h => by have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h; omega) both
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
  have mdiv : 4^g-1∣4^(p^e)-1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.pow_sub_one_mod_pow_sub_one,Nat.mod_eq_zero_of_dvd gg]; decide
  have qdiv := both.trans mdiv
  let x : ℕ := 2^(p^e)
  have xpos : 0<x := Nat.pow_pos (by decide)
  have diff : 4^(p^e)-1=(x+1)*(x-1) := by
    rw [show 4=2*2 by decide,Nat.mul_pow]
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


def oddExceptionalPart (a : ℕ) := (a.primeFactorsList.filter (fun p => decide (p%3=2))).prod

theorem odd_exceptional_part_dvd_totient {a d k : ℕ} (ha : a ∈ candidates d k)
    (hao : Odd a) : oddExceptionalPart a ∣ d.totient := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp hpow
  cases j with
  | zero => simp
  | succ e =>
    have pos : a≠0 := by obtain ⟨j,h⟩ := hao; omega
    have sub := (List.filter_sublist (p:=fun p => decide (p%3=2)) (l:=a.primeFactorsList)).prod_dvd_prod
    rw [Nat.prod_primeFactorsList pos] at sub
    have pd := (dvd_pow_self _ (Nat.succ_ne_zero e)).trans hpow
    have mem : p ∈ a.primeFactorsList.filter (fun r => decide (r%3=2)) :=
      mem_list_primes_of_dvd_prod hp.prime
        (fun r h => (Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp h).1).prime) pd
    obtain ⟨q,hq,hqd,_,_,_,h⟩ := odd_prime_power_supplier ha hao hp
      (of_decide_eq_true (List.mem_filter.mp mem).2) e (hpow.trans sub)
    exact h.trans ((Nat.totient_prime hq) ▸ Nat.totient_dvd_of_dvd hqd)

/-- The successive levels of a prime power contribute independent totient factors. -/
theorem supplier_layers {d b p : ℕ} (hpos : 0<d) (podd : Odd p) (t : ℕ)
    (supply : ∀ j<t, ∃ q, q.Prime ∧ q∣d ∧ q%3=2 ∧ q∣b^(p^(j+1))+1 ∧
      ¬q∣b^(p^j)+1 ∧ p^(j+1)∣q-1) :
    p^(t*(t+1)/2) ∣ ∏ q ∈ d.primeFactors.filter (fun q => q%3=2 ∧ q∣b^(p^t)+1), (q-1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let S (i : ℕ) := d.primeFactors.filter (fun q => q%3=2 ∧ q∣b^(p^i)+1)
    obtain ⟨q,hq,hd,hr,hs,hn,hp⟩ := supply t (by omega)
    have old := ih (fun j hj => supply j (by omega))
    have nf : q∉S t := fun h => hn (Finset.mem_filter.mp h).2.2
    have hm : q∈S (t+1) := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,hpos.ne'⟩,hr,hs⟩
    have lifts : b^(p^t)+1∣b^(p^(t+1))+1 := by
      obtain ⟨j,hj⟩ := podd
      rw [pow_succ, Nat.pow_mul]
      nth_rw 3 [hj]
      exact odd_power_plus
    have inc : insert q (S t) ⊆ S (t+1) := by
      intro r h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact hm
      · obtain ⟨mem,mod3,div⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨mem,mod3,div.trans lifts⟩
    have sub := Finset.prod_dvd_prod_of_subset (insert q (S t)) (S (t+1)) (fun r : ℕ => r-1) inc
    rw [Finset.prod_insert nf] at sub
    have eq : (t+1)*(t+1+1)/2 = (t+1)+t*(t+1)/2 := by
      have ar : (t+1)*(t+1+1)=t*(t+1)+2*(t+1) := by grind
      omega
    rw [eq,pow_add]
    exact (Nat.mul_dvd_mul hp old).trans sub

theorem odd_triangular_bound {d k a p : ℕ} (ha : a∈candidates d k) (hd : 0<d)
    (hao : Odd a) (hp : p.Prime) (hr : p%3=2) (t : ℕ) (div : p^t∣a) :
    p^(t*(t+1)/2)∣d.totient := by
  cases t with
  | zero => simp
  | succ t =>
    have pd := (dvd_pow_self _ (Nat.succ_ne_zero t)).trans div
    have po := hp.odd_of_ne_two (fun e => hao.not_two_dvd_nat (e ▸ pd))
    have bound := supplier_layers (b:=2) hd po (t+1) (fun j hj =>
      odd_prime_power_supplier ha hao hp hr j ((pow_dvd_pow _ (show j+1≤t+1 by omega)).trans div))
    have sub := Finset.prod_dvd_prod_of_subset _ d.primeFactors (fun q : ℕ => q-1)
      (Finset.filter_subset (fun q => q%3=2 ∧ q∣2^(p^(t+1))+1) d.primeFactors)
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact (bound.trans sub).trans (Nat.dvd_mul_left _ _)

theorem twice_odd_triangular_bound {d k a u p : ℕ} (ha : a∈candidates d k)
    (hd : 0<d) (hd3 : ¬3∣d) (he : a=2*u) (hu : Odd u) (hp : p.Prime)
    (h5 : p≠5) (exc : p%8=5 ∨ p%8=7) (t : ℕ) (div : p^t∣u) :
    p^(t*(t+1)/2)∣d.totient := by
  have po := hp.odd_of_ne_two (by omega)
  have bound := supplier_layers (b:=4) hd po t (fun j hj =>
    primitive_power_witness ha hd3 he hu hp h5 exc j ((pow_dvd_pow _ (show j+1≤t by omega)).trans div))
  have sub := Finset.prod_dvd_prod_of_subset _ d.primeFactors (fun q : ℕ => q-1)
    (Finset.filter_subset (fun q => q%3=2 ∧ q∣4^(p^t)+1) d.primeFactors)
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact (bound.trans sub).trans (Nat.dvd_mul_left _ _)

end Erdos1052Exponent
#print axioms Erdos1052Exponent.odd_exceptional_part_dvd_totient
#print axioms Erdos1052Exponent.odd_triangular_bound
#print axioms Erdos1052Exponent.twice_odd_triangular_bound
