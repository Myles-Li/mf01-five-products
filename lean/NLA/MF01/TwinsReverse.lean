import NLA.MF01.TwinsInitial
import NLA.MF01.LastIntegralRead
import NLA.MF01.LastDiv

/-! Two short reversed powers recover both local roots and their
first missing coefficients. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13]
variable {P U D : F[X]} {k : ℕ} {H j : F}

lemma first_error {S T Q : F[X]} {n : ℕ}
    (hs : S.coeff 0=1) (ht : T.coeff 0=1) (hd : S.natDegree<n)
    (hr : X^n∣S^2-Q) (hp : X^(n+1)∣T^2-Q) :
    X^n∣S-T ∧ (S^2-Q).coeff n= -2*T.coeff n := by
  have hh : X^n∣S-T := by
    apply unique_rev hs ht
    convert dvd_sub hr ((pow_dvd_pow _ (Nat.le_succ n)).trans hp) using 1;ring
  refine ⟨hh,?_⟩
  have he := X_pow_dvd_iff.mp hp n (Nat.lt_succ_self n)
  obtain ⟨A,hA⟩ := hh
  have hc (W : F[X]) : (X^n*W).coeff n=W.coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul W n 0
  have h1 := congrArg (fun R : F[X] => R.coeff n) hA
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt hd,hc] at h1
  have h2 : S^2-T^2=X^n*(A*(S+T)) := by rw [← mul_assoc,← hA];ring
  have h3 := congrArg (fun R : F[X] => R.coeff n) h2
  rw [coeff_sub,hc,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero,coeff_add,hs,ht,← h1] at h3
  rw [coeff_sub] at he ⊢
  linear_combination h3+he

structure Read (P U D : F[X]) (H j : F) : Prop where
  octic : X^10∣reflect 8 P-D^7
  quartic : X^5∣reflect 4 U-D^10
  ninth : (D^7).coeff 9=0
  high : H= -2*(D^7).coeff 10
  low : j= -2*(D^10).coeff 5

theorem Side.read (h : Side k P U H j)
    (hd : D.coeff 0=1) (hd' : D.natDegree<10) (ha : X^10∣(reflect 8 P)^2-D) :
    Read P U D H j := by
  have hp : (reflect 8 P).natDegree≤8 := natDegree_reflect_le.trans (max_le le_rfl h.degP)
  have hu : (reflect 4 U).natDegree≤4 := natDegree_reflect_le.trans (max_le le_rfl h.degU)
  have hp0 : (reflect 8 P).coeff 0=1 := by
    rw [coeff_reflect,revAt_le (by decide : 0≤8),Nat.sub_zero,h.topP]
  have hu0 : (reflect 4 U).coeff 0=1 := by
    rw [coeff_reflect,revAt_le (by decide : 0≤4),Nat.sub_zero,h.topU]
  have hz (m : ℕ) : (D^m).coeff 0=1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hd,one_pow]
  have he (m : ℕ) : X^13∣D^(13+m)-D^m := by
    rw [pow_add,← sub_one_mul];exact dvd_mul_of_dvd_left (unit_thirteen hd) _
  have ho : X^(10+1)∣(D^7)^2-D := by
    rw [← pow_mul]
    simpa only [pow_one] using (pow_dvd_pow _ (by decide : 10+1≤13)).trans (he 1)
  obtain ⟨hox,hH⟩ := first_error hp0 (hz 7) (hp.trans_lt (by decide)) ha ho
  have hq : X^(5+1)∣(D^10)^2-reflect 8 P := by
    rw [← pow_mul]
    convert dvd_sub ((pow_dvd_pow _ (by decide : 5+1≤13)).trans (he 7))
      ((pow_dvd_pow _ (by decide : 5+1≤10)).trans hox) using 1
    ring
  have hv := rev_sq h.degU (by decide : 5≤4+4) h.step
  obtain ⟨hux,hj⟩ := first_error hu0 (hz 10) (hu.trans_lt (by decide)) hv hq
  refine ⟨hox,hux,?_,?_,?_⟩
  · have hn := coeff_dvd_sub hox (by decide : 9<10)
    rw [← hn,coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by decide : 8<9))]
  · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt hd',sub_zero,sq,← reflect_mul _ _ h.degP h.degP,
      ← sq,coeff_reflect,revAt_le (by decide : 10≤8+8)] at hH
    exact h.sixth.symm.trans hH
  rw [sq,← reflect_mul _ _ h.degU h.degU,← sq,← reflect_sub,coeff_reflect,
    revAt_le (by decide : 5≤4+4)] at hj
  exact h.third.symm.trans hj

end MF01.LastGate.ContactLift.Ends.Twins
