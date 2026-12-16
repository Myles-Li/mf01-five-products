import NLA.MF01.TwinsTangent

/-! Resolve the remaining relative scale of the two inputs using
their fifth and thirteenth coefficients. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {k : ℕ} {j : F}


variable [CharP F 13] {a b c x : F}

lemma Read.right_linear (h : Side 14 P U 0 j) (hr : Read P U (two a b) 0 j) (hj : j≠0)
    (hv : rho P U≠0) : b=0 ∧ a≠0 ∧ j=3*a^5 ∧ rho P U=a^13 := by
  have h5 : (P^2).coeff 5=0 := by
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h.right_balance
  have he : rho P U=2*((two a b^7).coeff 5*(two a b^7).coeff 8+
      (two a b^7).coeff 6*(two a b^7).coeff 7) := by
    rw [h.third_sub (by decide) h5,h.right_fourth,zero_mul,sub_zero,hr.cubic]
  obtain ⟨_,ha,hb⟩ := hr.factors.low_case hj
  rcases hb with rfl|rfl
  · refine ⟨rfl,ha,?_,?_⟩
    · rw [hr.factors.low];linear_combination -15*a^5*(Outer.thirteen (R:=F))
    rw [he]
    simp only [two,quad_coeff]
    norm_num [Finset.sum_range_succ,Nat.choose]
    linear_combination a^13*(Outer.thirteen (R:=F))
  exfalso;apply hv
  rw [he]
  have hz : (two a (-3*a^2)^7).coeff 5=0 := by
    rw [two,quad_coeff]
    norm_num [Finset.sum_range_succ,Nat.choose]
    linear_combination 42*a^5*(Outer.thirteen (R:=F))
  have hu : (two a (-3*a^2)^7).coeff 7=0 := by
    rw [two,quad_coeff]
    norm_num [Finset.sum_range_succ,Nat.choose]
    linear_combination -155*a^7*(Outer.thirteen (R:=F))
  rw [hz,hu];ring

lemma relative (hx : x≠0) (hc : c^2=11*b^3) (hj : j=3*x^5)
    (hi : -j=2*b*c) (he : 2*b^5*c=4*x^13) : b= -2*x^2 ∧ c=4*x^3 := by
  have hp := Outer.thirteen (R:=F)
  have hu : 3*x^5+2*b*c=0 := by linear_combination -hj-hi
  have h3 : (3:F)≠0 := by
    exact_mod_cast (show ((3:ℕ):F)≠0 from fun hz => (by decide : ¬13∣3)
      ((CharP.cast_eq_zero_iff _ 13 3).mp hz))
  have h4 : b^4=3*x^8 := by
    apply mul_left_cancel₀ (mul_ne_zero h3 (pow_ne_zero 5 hx))
    linear_combination b^4*hu-he-x^13*hp
  have h5 : b^5=7*x^10 := by
    have h44 : (44:F)≠0 := by
      exact_mod_cast (show ((44:ℕ):F)≠0 from fun hz => (by decide : ¬13∣44)
        ((CharP.cast_eq_zero_iff _ 13 44).mp hz))
    apply mul_left_cancel₀ h44
    linear_combination -(3*x^5-2*b*c)*hu-4*b^2*hc-23*x^10*hp
  have hb : b= -2*x^2 := by
    apply mul_left_cancel₀ (mul_ne_zero h3 (pow_ne_zero 8 hx))
    linear_combination h5-b*h4+x^10*hp
  refine ⟨hb,?_⟩
  rw [hb] at hu
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (two_unit13 (F:=F)) hx))
  linear_combination -hu-x^5*hp

end MF01.LastGate.ContactLift.Ends.Twins
