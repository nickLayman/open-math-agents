import research.A400171EightyCertificate

namespace A400171
open OMA.S_oeis_a400171 Finset

private theorem familyTest80_sound {q product log derivative : ℕ}
    (checked : familyTest80 q product log derivative = true) :
    ∀ row ∈ obstructionData80,
      (q = row.2.1 → log ≡ row.2.2.1 [MOD q]) ∧
      (q < row.2.1 → row.1 ∣ product →
        row.1 * (log - row.2.2.1) ∣ derivative - (product / row.1) * row.2.2.2 →
        product / row.1 ∈ ({1,2,10,5005} : Finset ℕ)) := by
  intro row member
  have facts := List.all_eq_true.mp checked row member
  simp only [Bool.and_eq_true, Bool.or_eq_true] at facts
  constructor
  · intro eq
    simpa [eq, Nat.ModEq] using facts.1
  · intro lt md vd
    have modm := Nat.mod_eq_zero_of_dvd md
    have modden := Nat.mod_eq_zero_of_dvd vd
    simpa [lt, modm, modden, or_assoc] using facts.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_metadata_fast80 : ∀ row ∈ obstructionData80,
    (2 ≤ row.2.1 ∧ row.2.1.minFac = row.2.1) ∧ row.2.1 ≤ 8807 ∧ ¬row.2.1 ∣ row.1 ∧
      row.2.2.1 = primorialLog row.1 ∧ row.2.2.2 = arithmeticDerivative row.1 := by
  decide +kernel

private theorem witness_metadata80 : ∀ row ∈ obstructionData80,
    row.2.1.Prime ∧ row.2.1 ≤ 8807 ∧ ¬row.2.1 ∣ row.1 ∧
      row.2.2.1 = primorialLog row.1 ∧ row.2.2.2 = arithmeticDerivative row.1 := by
  simpa only [← Nat.prime_def_minFac] using witness_metadata_fast80

private theorem family_checked80 {q : ℕ} (hq : q.Prime) (bound : q ≤ 8807) :
    ∀ row ∈ obstructionData80,
    (q = row.2.1 → primorialLog (primorial q) ≡ primorialLog row.1 [MOD q]) ∧
    (q < row.2.1 → row.1 ∣ primorial q →
      row.1 * (primorialLog (primorial q) - primorialLog row.1) ∣
        arithmeticDerivative (primorial q) - (primorial q / row.1) * arithmeticDerivative row.1 →
      primorial q / row.1 ∈ ({1,2,10,5005} : Finset ℕ)) := by
  have start : scanPrimorial familyTest80 8807 0 (primorial 0)
      (primorialLog (primorial 0)) (arithmeticDerivative (primorial 0)) = true := by
    have certificate := eighty_family_certificate
    rw [scanPrimorialFast_eq] at certificate
    simpa [primorialLog, arithmeticDerivative] using certificate
  have checked := scanPrimorial_sound familyTest80 8807 0 start q hq hq.pos (by simpa using bound)
  have facts := familyTest80_sound checked
  intro row member
  obtain ⟨_,_,_,log_value,derivative_value⟩ := witness_metadata80 row member
  simpa only [log_value,derivative_value] using facts row member

theorem classify_eighty_obstruction_complements {q k m : ℕ} (hq : q.Prime) (hk : 1 < k)
    (shape : m ∈ obstructionData80.map Prod.fst)
    (prod : k*m = primorial q) (divides : primorialLog k ∣ arithmeticDerivative k) :
    k ∈ ({2,10,5005} : Finset ℕ) := by
  obtain ⟨⟨m',p,l,d⟩, member, eq⟩ := List.mem_map.mp shape
  change m' = m at eq
  subst m'
  obtain ⟨hp, bound, absent,_,_⟩ := witness_metadata80 (m,p,l,d) member
  change p.Prime at hp
  change p ≤ 8807 at bound
  change ¬p ∣ m at absent
  have residue := (family_checked80 hp bound (m,p,l,d) member).1 rfl
  have small : q < p := by
    by_contra large
    exact omitted_product_obstruction hp (by omega) absent residue prod divides
  have kn : k ≠ 0 := by omega
  have mn : m ≠ 0 := right_ne_zero_of_mul (by rw [prod]; exact primorial_ne_zero q)
  have kEq : primorial q / m = k := Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero mn) prod.symm
  have logs := log_mul kn mn
  have ders := derivative_mul kn mn
  rw [prod] at logs ders
  have test : m * (primorialLog (primorial q) - primorialLog m) ∣
      arithmeticDerivative (primorial q) - (primorial q / m) * arithmeticDerivative m := by
    rw [logs, ders, kEq, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact mul_dvd_mul_left m divides
  have mem := (family_checked80 hq (by omega) (m,p,l,d) member).2 small
    (by rw [← prod]; exact dvd_mul_left m k) test
  rw [kEq] at mem
  simpa [show k ≠ 1 by omega] using mem

theorem eighty_omission_excludes_multiplier {q m u : ℕ} (hq : q.Prime)
    (shape : m ∈ obstructionData80.map Prod.fst)
    (md : m ∣ primorial q) (miss : ¬q ∣ m) (hu : 2 ≤ u) :
    arithmeticDerivative (primorial q) ≠
      (primorial q / m) * arithmeticDerivative m +
      m * (u * (primorialLog (primorial q) - primorialLog m)) := by
  intro identity
  let k := primorial q / m
  have prod : k*m = primorial q := Nat.div_mul_cancel md
  have nz : k*m ≠ 0 := by rw [prod]; exact primorial_ne_zero q
  have kn := left_ne_zero_of_mul nz
  have mn := right_ne_zero_of_mul nz
  have qk : q ∣ k :=
    (hq.dvd_mul.mp (prod ▸ hq.dvd_primorial_iff.mpr le_rfl)).resolve_right miss
  have hk : 1 < k := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero kn) qk)
  have logs := log_mul kn mn
  have ders := derivative_mul kn mn
  rw [prod] at logs ders
  change arithmeticDerivative (primorial q) = k * arithmeticDerivative m +
    m * (u * (primorialLog (primorial q) - primorialLog m)) at identity
  rw [logs, Nat.add_sub_cancel, ders] at identity
  have cancel : m * arithmeticDerivative k = m * (u * primorialLog k) := by omega
  have eq : arithmeticDerivative k = u * primorialLog k :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero mn) cancel
  have div : primorialLog k ∣ arithmeticDerivative k := by rw [eq]; exact dvd_mul_left _ _
  have mem := classify_eighty_obstruction_complements hq hk shape prod div
  have values : arithmeticDerivative k = primorialLog k ∧ 0 < primorialLog k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h|h|h <;> rw [h] <;> decide +kernel
  rw [values.1] at eq
  have one : u = 1 := Nat.eq_of_mul_eq_mul_right values.2 (by simpa using eq.symm)
  omega

/-- Each classified omitted product has a checked fixed-prefix obstruction,
which can also constrain larger omitted products containing it. -/
theorem eighty_obstruction_witness {m : ℕ} (shape : m ∈ obstructionData80.map Prod.fst) :
    ∃ p, p.Prime ∧ p ≤ 8807 ∧ ¬p ∣ m ∧
      primorialLog (primorial p) ≡ primorialLog m [MOD p] := by
  obtain ⟨⟨m',p,l,d⟩, member, eq⟩ := List.mem_map.mp shape
  change m' = m at eq
  subst m'
  obtain ⟨hp,bound,absent,_,_⟩ := witness_metadata80 (m,p,l,d) member
  exact ⟨p,hp,bound,absent,(family_checked80 hp bound (m,p,l,d) member).1 rfl⟩

end A400171
#print axioms A400171.classify_eighty_obstruction_complements
#print axioms A400171.eighty_omission_excludes_multiplier
#print axioms A400171.eighty_obstruction_witness
