import NLA.MF01.TwinsFlat

/-! Reuse the balanced branch's cubic ninth-row identity. The
tenth row and the fifth coefficient have a common invariant form. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
open CrossLift
variable {F : Type*} [Field F] [CharP F 13] {a b c : F}

def delta (a b : F) := a^2-3*b

lemma disc_eq (a b c : F) : line a b c^2-delta a b^3=disc a b c := by
  rw [line,delta,disc]
  linear_combination (a^4*b+a^3*c-2*a^2*b^2+2*a*b*c+2*b^3+3*c^2)*(Outer.thirteen (R:=F))

set_option maxHeartbeats 850000 in
lemma tenth_cubic (a b c : F) : (rev3 a b c^7).coeff 10=
    (3*a^2*b+a*c-5*b^2)*disc a b c := by
  rw [rev3,pow_shift_coeff,disc]
  simp only [quad_coeff]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (3*a^5*b*c+2*a^4*b^3+8*a^4*c^2+32*a^3*b^2*c+9*a^2*b^4+
    46*a^2*b*c^2+33*a*b^3*c+10*a*c^3+2*b^5+20*b^2*c^2)*(Outer.thirteen (R:=F))

set_option maxHeartbeats 850000 in
lemma fifth_cubic (a b c : F) :
    -2*(rev3 a b c^10).coeff 5=3*delta a b*line a b c := by
  rw [rev3,pow_shift_coeff,delta,line]
  simp only [quad_coeff]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (-39*a^5-129*a^3*b-57*a^2*c-54*a*b^2-9*b*c)*(Outer.thirteen (R:=F))

lemma Flat.cubic (h : Flat a b c 0) : disc a b c=0 := by
  have h9 : (rev3 a b c^7).coeff 9=0 := by simpa [four,two,rev3] using h.ninth
  have h10 : (rev3 a b c^7).coeff 10=0 := by simpa [four,two,rev3] using h.tenth
  by_contra hn
  have hl := (CrossLift.factors h9).resolve_right hn
  rw [tenth_cubic] at h10
  have he := (mul_eq_zero.mp h10).resolve_right hn
  have hm : delta a b^2=0 := by
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    unfold delta
    unfold line at hl
    linear_combination 2*a*hl-he+(-a^2*b-a*c+b^2)*(Outer.thirteen (R:=F))
  exact hn (by rw [← disc_eq,hl,sq_eq_zero_iff.mp hm];ring)

lemma parameters (h : disc a b c=0) : ∃ r : F, delta a b=r^2 ∧ line a b c=r^3 := by
  have he := disc_eq a b c
  rw [h,sub_eq_zero] at he
  by_cases hm : delta a b=0
  · rw [hm,zero_pow (by decide : (3:ℕ)≠0)] at he
    exact ⟨0,by rw [hm];ring,by rw [sq_eq_zero_iff.mp he];ring⟩
  obtain ⟨r,hr⟩ := ((isUnit_iff_ne_zero.mpr hm).dvd : delta a b∣line a b c)
  have h2 : delta a b=r^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    rw [hr] at he
    linear_combination -he
  exact ⟨r,h2,by rw [hr,h2];ring⟩

end MF01.LastGate.ContactLift.Ends.Twins
