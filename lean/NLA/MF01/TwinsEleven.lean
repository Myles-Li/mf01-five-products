import NLA.MF01.TwinsJoint

/-! The joint fifth coefficient relation in reverse order. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] {P U D : F[X]} {k : ℕ} {H j : F}

lemma power_first (n : ℕ) (h : D.coeff 0=1) : (D^n).coeff 1=n*D.coeff 1 := by
  have hz (i : ℕ) : (D^i).coeff 0=1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,h,one_pow]
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => (D^n).coeff j*D.coeff k)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,h,hz,ih,Nat.cast_succ]
    ring

lemma gap_next {R T : F[X]} (hR : R.natDegree≤8) (ht : T.coeff 0=1)
    (he : X^10∣R-T) :
    (R^2).coeff 11=(T^2).coeff 11-2*T.coeff 11-2*T.coeff 1*T.coeff 10 := by
  have h0 := coeff_dvd_sub he (by decide : 0<10)
  have h1 := coeff_dvd_sub he (by decide : 1<10)
  obtain ⟨A,hA⟩ := he
  have ha := congrArg (fun p : F[X] => p.coeff 10) hA
  have hb := congrArg (fun p : F[X] => p.coeff 11) hA
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by decide : 8<10)),
    coeff_X_pow_mul _ 10 0] at ha
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by decide : 8<11)),
    coeff_X_pow_mul _ 10 1] at hb
  have h2 : R^2-T^2=X^10*(A*(R+T)) := by rw [← mul_assoc,← hA];ring
  have h3 := congrArg (fun p : F[X] => p.coeff 11) h2
  rw [coeff_sub,coeff_X_pow_mul _ 10 1,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => A.coeff j*(R+T).coeff k)] at h3
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,coeff_add,h1,h0,ht,
    ← ha,← hb] at h3
  linear_combination h3

variable [CharP F 13]
lemma Read.eleven (h : Read P U D H j) (hs : Side k P U H j)
    (hd : D.coeff 0=1) (hn : D.natDegree<11) :
    2*(P^2).coeff 5-3*U.coeff 3*H= -4*((D^7).coeff 11+4*D.coeff 1*H) := by
  have hg : (D^7).coeff 0=1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hd,one_pow]
  have hr : (reflect 8 P).natDegree≤8 := natDegree_reflect_le.trans (max_le le_rfl hs.degP)
  have he := gap_next hr hg h.octic
  have hh : X^13∣(D^7)^2-D := by
    rw [← pow_mul,show 7*2=(13+1:ℕ) by decide,pow_succ D,← sub_one_mul]
    exact dvd_mul_of_dvd_left (unit_thirteen hd) _
  have ht := coeff_dvd_sub hh (by decide : 11<13)
  rw [coeff_eq_zero_of_natDegree_lt hn] at ht
  have hu := coeff_dvd_sub h.quartic (by decide : 1<5)
  rw [coeff_reflect,revAt_le (by decide : 1≤4),power_first 10 hd,Nat.cast_ofNat] at hu
  rw [ht,power_first 7 hd,Nat.cast_ofNat,sq,← reflect_mul _ _ hs.degP hs.degP,← sq,
    coeff_reflect,revAt_le (by decide : 11≤8+8)] at he
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at hu he
  rw [he,hu,h.high]
  ring

lemma eleven_two (a b : F) : (two a b^7).coeff 11+
    4*a*(-2*(two a b^7).coeff 10)=4*b*(two a b^7).coeff 9 := by
  rw [tenth_two,ninth_two,two,quad_coeff]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (19*a^3*b^4+6*a*b^5+24*a^5*b^3)*(Outer.thirteen (R:=F))

end MF01.LastGate.ContactLift.Ends.Twins
