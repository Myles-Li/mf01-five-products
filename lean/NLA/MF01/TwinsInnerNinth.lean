import NLA.MF01.TwinsPureRestrictions

/-! The first error at order nine need not vanish at the cubic boundary.
Recover it without assuming that this inner profile is a Side. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

structure ShortTwo (P U : F[X]) (x y : F) : Prop where
  octic : X^9∣reflect 8 P-two x y^7
  quartic : X^5∣reflect 4 U-two x y^10

lemma Read.short_two {j : F} (h : Read P U (two x y) H j) : ShortTwo P U x y :=
  ⟨(pow_dvd_pow _ (by decide : 9≤10)).trans h.octic,h.quartic⟩

variable [CharP F 13]

lemma short_ninth (dp : P.natDegree≤8) (tp : P.coeff 8=1)
    (du : U.natDegree≤4) (tu : U.coeff 4=1) (st : (U^2-P).natDegree≤3)
    (hd : D.coeff 0=1) (hd' : D.natDegree<9) (ha : X^9∣(reflect 8 P)^2-D) :
    X^9∣reflect 8 P-D^7 ∧ X^5∣reflect 4 U-D^10 ∧
    (P^2).coeff 7= -2*(D^7).coeff 9 ∧ (U^2-P).coeff 3= -2*(D^10).coeff 5 := by
  have hp : (reflect 8 P).natDegree≤8 := natDegree_reflect_le.trans (max_le le_rfl dp)
  have hu : (reflect 4 U).natDegree≤4 := natDegree_reflect_le.trans (max_le le_rfl du)
  have hp0 : (reflect 8 P).coeff 0=1 := by
    rw [coeff_reflect,revAt_le (by decide : 0≤8),Nat.sub_zero,tp]
  have hu0 : (reflect 4 U).coeff 0=1 := by
    rw [coeff_reflect,revAt_le (by decide : 0≤4),Nat.sub_zero,tu]
  have hz (m : ℕ) : (D^m).coeff 0=1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hd,one_pow]
  have he (m : ℕ) : X^13∣D^(13+m)-D^m := by
    rw [pow_add,← sub_one_mul];exact dvd_mul_of_dvd_left (unit_thirteen hd) _
  have ho : X^(9+1)∣(D^7)^2-D := by
    rw [← pow_mul]
    simpa only [pow_one] using (pow_dvd_pow _ (by decide : 9+1≤13)).trans (he 1)
  obtain ⟨hox,hH⟩ := first_error hp0 (hz 7) (hp.trans_lt (by decide)) ha ho
  have hq : X^(5+1)∣(D^10)^2-reflect 8 P := by
    rw [← pow_mul]
    convert dvd_sub ((pow_dvd_pow _ (by decide : 5+1≤13)).trans (he 7))
      ((pow_dvd_pow _ (by decide : 5+1≤9)).trans hox) using 1
    ring
  have hv := rev_sq du (by decide : 5≤4+4) st
  obtain ⟨hux,hj⟩ := first_error hu0 (hz 10) (hu.trans_lt (by decide)) hv hq
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt hd',sub_zero,sq,← reflect_mul _ _ dp dp,
      ← sq,coeff_reflect,revAt_le (by decide : 9≤8+8)] at hH
  rw [sq,← reflect_mul _ _ du du,← sq,← reflect_sub,coeff_reflect,
    revAt_le (by decide : 5≤4+4)] at hj
  exact ⟨hox,hux,hH,hj⟩

lemma short_boundary (dp : P.natDegree≤8) (tp : P.coeff 8=1)
    (du : U.natDegree≤4) (tu : U.coeff 4=1) (st : (U^2-P).natDegree≤3)
    (hv : ∀ i, 8 ≤ i → i<14 → (P^2).coeff i=0)
    (h7 : (P^2).coeff 7≠0) (h3 : (U^2-P).coeff 3=0) :
    ∃ x, ShortTwo P U x (-4*x^2) ∧ (P^2).coeff 7=5*x^9 := by
  let a := (P^2).coeff 15
  let b := (P^2).coeff 14
  have h16 : (P^2).coeff 16=1 := by rw [sq,(leading_pair dp dp).1,tp,mul_one]
  have ha : X^9∣(reflect 8 P)^2-two a b := by
    rw [sq,← reflect_mul _ _ dp dp,← sq,X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub,sub_eq_zero,coeff_reflect,revAt_le (by omega)]
    by_cases hj : i≤2
    · interval_cases i <;> norm_num [two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,h16,a,b]
    rw [hv _ (by omega) (by omega),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by unfold two;compute_degree) (by omega : 2 < i))]
  obtain ⟨ho,hu,hn,hl⟩ := short_ninth dp tp du tu st
    (by simp [two]) (by unfold two;compute_degree;decide) ha
  rw [ninth_two] at hn
  rw [h3,fifth_two] at hl
  have he : b= -4*a^2 := by
    by_contra ht
    have hz : 8*a*(b-6*a^2)=0 := (mul_eq_zero.mp hl.symm).resolve_right
      (by intro he;apply ht;linear_combination he)
    have h8 : (8:F)≠0 := by rw [show (8:F)=2^3 by norm_num];exact pow_ne_zero _ two_unit13
    apply h7
    apply mul_left_cancel₀ h8
    linear_combination 8*hn-2*b^2*(b+3*a^2)*hz
  refine ⟨a,by rw [← he];exact ⟨ho,hu⟩,?_⟩
  rw [hn,he]
  linear_combination -25*a^9*(Outer.thirteen (R:=F))

omit [CharP F 13] in
lemma ShortTwo.p (h : ShortTwo P U x y) (i : ℕ) (hi : i≤8) :
    P.coeff i=(two x y^7).coeff (8-i) := by
  rw [← coeff_dvd_sub h.octic (by omega : 8-i<9),coeff_reflect,revAt_le (by omega),
    Nat.sub_sub_self hi]

omit [CharP F 13] in
lemma ShortTwo.u (h : ShortTwo P U x y) (i : ℕ) (hi : i≤4) :
    U.coeff i=(two x y^10).coeff (4-i) := by
  rw [← coeff_dvd_sub h.quartic (by omega : 4-i<5),coeff_reflect,revAt_le (by omega),
    Nat.sub_sub_self hi]

end MF01.LastGate.ContactLift.Ends.Twins
