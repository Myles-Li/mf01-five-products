import NLA.MF01.TwinsEarly

/-! After setting the first coefficient to one, use the quadratic
and cubic invariants as the only two coordinates. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
open CrossLift
variable {F : Type*} [Field F] [CharP F 13] {b c d : F}

lemma fifth_four (a b c d : F) :
    -2*(four a b c d^10).coeff 5=3*delta a b*line a b c+2*a*d := by
  have ht : (rev3 a b c).coeff 0=1 := by simp [rev3,coeff_one]
  have ha : (rev3 a b c).coeff 1=a := by
    norm_num [rev3,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_one]
  have he : four a b c d=rev3 a b c+C d*X^4 := rfl
  have hi : (rev3 a b c^9).coeff 1=9*a := by rw [power_first _ ht,ha,Nat.cast_ofNat]
  rw [he,pow_shift_coeff]
  norm_num [Finset.sum_range_succ,Nat.choose,hi]
  linear_combination fifth_cubic a b c-14*a*d*(Outer.thirteen (R:=F))

lemma Early.normalize (h : Early 1 b c d) (hd : d≠0) :
    ∃ x y : F, x≠0 ∧ y≠0 ∧ b=4*x-4 ∧ c=1-3*x+2*y ∧ d=5*x*y := by
  let x := delta (1:F) b
  let y := line (1:F) b c
  have he := fifth_four (1:F) b c d
  rw [h.fifth,mul_zero] at he
  have hz := Outer.thirteen (R:=F)
  have hv : d=5*x*y := by
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    change 0=3*x*y+2*1*d at he
    linear_combination -he-x*y*hz
  refine ⟨x,y,?_,?_,?_,?_,hv⟩
  · intro he';apply hd;rw [hv,he'];ring
  · intro he';apply hd;rw [hv,he'];ring
  · unfold x delta;linear_combination b*hz
  unfold x y delta line
  linear_combination (-b-c)*hz

end MF01.LastGate.ContactLift.Ends.Twins
