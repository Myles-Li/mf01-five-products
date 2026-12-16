import NLA.MF01.ExtraData7

open Polynomial
namespace MF01.Extra7
variable {R : Type*} [CommRing R] (p : Point R)
variable {S B L E : R[X]}

theorem vanish (hu : IsUnit (2:R)) (h : Six (pol p input) S B L E) :
    p.v = 0 ∧ p.u^7 = 0 ∧ p.w^2 = 0 ∧ p.g = 0 ∧ (7:R) = 0 := by
  have hs := identify p hu h.degS h.topS (h.degG.trans_lt (by decide))
    (by decide) rfl sqrt_ok
  subst S
  have hb := identify p hu h.degB h.topB (h.degJ.trans_lt (by decide))
    (by decide) rfl fourth_ok
  subst B
  have r0 := (eval_zero p row0).symm
  have r1 := (eval_zero p row1).symm
  have r2 := (eval_zero p row2).symm
  have r3 := (eval_zero p row3).symm
  have r4 := (eval_zero p row4).symm
  rw [← pol_at,pol_sqErr,coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide))] at r0
  rw [← pol_at,pol_sqErr,coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide))] at r1 r2 r3
  rw [skew_zero p h] at r4
  norm_num [expected0,expected1,expected2,expected3,expected4,J.eval,val] at r0 r1 r2 r3 r4
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination (2)*r0 + (2)*r1 + (3)*r3 + (-2)*r4 + (-1)*p.sv + (-3)*p.w*p.sw + (-3)*p.sg + (-2)*p.seven
  · linear_combination (1)*r4
  · linear_combination (-1)*r1 + (1)*r2 + (-3)*r3 + (3)*r4 + (-1)*p.u^6*p.su + (2)*p.w*p.sw + (2)*p.sg + (1)*p.seven
  · linear_combination (-3)*r1 + (-2)*r2 + (-2)*r3 + (-1)*r4 + (2)*p.u^6*p.su + (4)*p.w*p.sw + (4)*p.sg + (1)*p.seven
  · linear_combination (2)*r1 + (3)*r3 + (-2)*r4 + (-3)*p.w*p.sw + (-3)*p.sg + (-1)*p.seven

set_option maxHeartbeats 1000000 in
lemma input_identity :
    let r := 4+p.u
    let s := 3*(5+p.u)^2+p.v-r
    let t := 6+p.u-p.u^2+p.w-s
    pol p input = X^21*Hermite7.cubic r s t*(X+1)^8+C p.g*Hermite7.H 1 := by
  norm_num [pol,input,J.eval,J.num,val,Hermite7.cubic,Hermite7.H,map_ofNat]
  ring

end MF01.Extra7
