import NLA.MF01.ContactLevels

/-! Read all five normalized scalars back from two congruences.
If the corrected gap vanished, so would the entire second layer. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Pair
variable {F : Type*} [Field F] {t f g h s u : F} {A : F[X]}

noncomputable def signal (f g h s : F) :=
  (C f*X^6+C g*X^5)*(X-1)^16+C h*(X-1)^7*X^14+C s*X^13*(X*(X-1)^3)

lemma first_side :
    X^7∣signal f g h s-(C f*X^6+C g*X^5)*(X-1)^16 := by
  refine ⟨(C h*(X-1)^7+C s*(X-1)^3)*X^7,?_⟩
  rw [signal]
  ring

lemma other_side :
    (X-1)^8∣signal f g h s-(C h*(X-1)^7+C s*(X-1)^3)*X^14 := by
  refine ⟨(C f*X^6+C g*X^5)*(X-1)^8,?_⟩
  rw [signal]
  ring

lemma read_five (h0 : 1+t≠0) (h1 : t≠0)
    (hl : X^7∣A-signal f g h s*(X-C (t+1))^2)
    (hr : (X-1)^8∣A+C u-signal f g h s*(X-C (t+1))^2)
    (he : A=0) : u=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ s=0 := by
  subst A
  rw [zero_sub,dvd_neg] at hl
  have hu : u=0 := by
    obtain ⟨Q,hQ⟩ := hr
    have hh := congrArg (eval (1:F)) hQ
    simpa [signal] using hh
  rw [hu,map_zero,zero_add,zero_sub,dvd_neg] at hr
  have hc : IsCoprime X (X-C (t+1)) := irreducible_X.coprime_iff_not_dvd.mpr (by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_X,eval_C,zero_sub,neg_eq_zero]
    rwa [add_comm])
  have hi : Irreducible (X-1:F[X]) := by simpa using irreducible_X_sub_C (1:F)
  have hc' : IsCoprime (X-1) (X-C (t+1)) := hi.coprime_iff_not_dvd.mpr (by
    rw [← map_one C,dvd_iff_isRoot,IsRoot,eval_sub,eval_X,eval_C]
    simpa using h1)
  have hL := (dvd_sub_right (hc.pow.dvd_of_dvd_mul_right hl)).mp first_side
  have hR := (dvd_sub_right (hc'.pow.dvd_of_dvd_mul_right hr)).mp other_side
  have hL' := X_pow_dvd_iff.mp (coprime01.pow.dvd_of_dvd_mul_right hL)
  have hR' := X_pow_dvd_iff.mp (Local.shift.mp
    (coprime01.symm.pow.dvd_of_dvd_mul_right hR))
  simp only [map_add,taylor_mul,taylor_pow,taylor_X,taylor_C,map_sub,map_one,taylor_one,
    add_sub_cancel_right] at hR'
  refine ⟨hu,?_,?_,?_,?_⟩
  · simpa [coeff_add,coeff_C_mul_X_pow] using hL' 6 (by decide)
  · simpa [coeff_add,coeff_C_mul_X_pow] using hL' 5 (by decide)
  · simpa [coeff_add,coeff_C_mul_X_pow] using hR' 7 (by decide)
  · simpa [coeff_add,coeff_C_mul_X_pow] using hR' 3 (by decide)

variable [CharP F 13]
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem recover (ht : t^2-2*t+7=0)
    (hn : u≠0 ∨ f≠0 ∨ g≠0 ∨ h≠0 ∨ s≠0 ∨ A≠0)
    (hl : X^7∣A-signal f g h s*(X-C (t+1))^2)
    (hr : (X-1)^8∣A+C u-signal f g h s*(X-C (t+1))^2) :
    A≠0 ∧ X^5∣A ∧ (X-1)^7∣A+C u-C s*base t := by
  refine ⟨?_,?_,?_⟩
  · intro he
    obtain ⟨h1,h0⟩ := quadratic_units ht
    obtain ⟨h2,h3,h4,h5,h6⟩ := read_five h0 h1 hl hr he
    simp only [he,h2,h3,h4,h5,h6,ne_eq,not_true_eq_false,or_self] at hn
  · have hs : X^5∣signal f g h s := by
      refine ⟨(C f*X+C g)*(X-1)^16+C h*(X-1)^7*X^9+C s*X^9*(X-1)^3,?_⟩
      rw [signal]
      ring
    exact (dvd_sub_left (dvd_mul_of_dvd_left hs _)).mp
      ((pow_dvd_pow _ (by decide : 5≤7)).trans hl)
  have hx : (X-1)^7∣signal f g h s*(X-C (t+1))^2-C s*base t := by
    refine ⟨((C f*X^6+C g*X^5)*(X-1)^9+C h*X^14+
      C s*X*(X-1)^9)*(X-C (t+1))^2,?_⟩
    have hh : (X-1:F[X])^13=X^13-1 := by rw [sub_pow_char (p:=13),one_pow]
    rw [signal,base]
    linear_combination -C s*X*(X-1)^3*(X-C (t+1))^2*hh
  convert dvd_add ((pow_dvd_pow _ (by decide : 7≤8)).trans hr) hx using 1
  ring

end MF01.LastGate.ContactLift.Pair
