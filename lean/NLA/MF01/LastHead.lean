import NLA.MF01.LastFlow

open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]

omit [CharP F 13] in
lemma third_product (f g : F[X]) :
    (f*g).coeff 2=f.coeff 0*g.coeff 2+f.coeff 1*g.coeff 1+f.coeff 2*g.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*g.coeff j)]
  simp [Finset.sum_range_succ]

omit [CharP F 13] in
lemma const_d (f : F[X]) : (derivative f).coeff 0=f.coeff 1 := by
  simp [coeff_derivative]

omit [CharP F 13] in
lemma next_d (f : F[X]) : (derivative f).coeff 1=f.coeff 2*2 := by
  norm_num [coeff_derivative]

namespace ContactFlow
variable {U W A Z Q : F[X]} (h : ContactFlow U W A Z)
include h

lemma start_W :
    2*W.coeff 1=U.coeff 1 ∧ 2*W.coeff 2=U.coeff 2-W.coeff 1^2 := by
  have h1 : A.coeff 1=0 := by rw [← const_d,h.flat,coeff_zero]
  have h2 : A.coeff 2=0 := by
    apply mul_right_cancel₀ (two_unit13 (F:=F))
    rw [← next_d,h.flat,coeff_zero,zero_mul]
  have hs : X^19∣W*W-A*U := ⟨Z,by rw [← sq,h.sqr,add_sub_cancel_left]⟩
  have h1' := coeff_dvd_sub hs (by decide : 1<19)
  have h2' := coeff_dvd_sub hs (by decide : 2<19)
  rw [next_product,next_product,h.w,h.start,h1] at h1'
  rw [third_product,third_product,h.w,h.start,h1,h2] at h2'
  constructor
  · linear_combination h1'
  linear_combination h2'

omit [CharP F 13] in
lemma small_driving :
    (driving U Z).coeff 0=6*Z.coeff 0 ∧
    (driving U Z).coeff 1=5*U.coeff 1*Z.coeff 0+7*Z.coeff 1 ∧
    (driving U Z).coeff 2=4*U.coeff 2*Z.coeff 0+22*U.coeff 1*Z.coeff 1 := by
  have he : driving U Z=C 6*(U*Z)+(U*derivative Z-derivative U*Z)*X := by
    rw [driving,map_ofNat,mul_assoc]
  refine ⟨?_,?_,?_⟩
  · rw [he,coeff_add,coeff_C_mul,const_product,h.u,coeff_mul_X_zero]
    ring
  · rw [he,coeff_add,coeff_C_mul,next_product,coeff_mul_X,coeff_sub,
      const_product,const_product,const_d,const_d,h.u]
    ring
  · rw [he,coeff_add,coeff_C_mul,third_product,coeff_mul_X,coeff_sub,
      next_product,next_product,const_d,const_d,next_d,next_d,h.u,h.skew]
    ring

theorem first_three (hq : W*Q=driving U Z) :
    Q.coeff 0=6*Z.coeff 0 ∧
    Q.coeff 1=2*U.coeff 1*Z.coeff 0+7*Z.coeff 1 ∧
    Q.coeff 2=(U.coeff 2+3*U.coeff 1^2)*Z.coeff 0-U.coeff 1*Z.coeff 1 := by
  obtain ⟨h0,h1,h2⟩ := h.small_driving
  obtain ⟨hs,ht⟩ := h.start_W
  rw [← hq,const_product,h.w,one_mul] at h0
  rw [← hq,next_product,h.w,h0] at h1
  rw [← hq,third_product,h.w,h0] at h2
  have he : Q.coeff 1=2*U.coeff 1*Z.coeff 0+7*Z.coeff 1 := by
    linear_combination h1-3*Z.coeff 0*hs
  refine ⟨h0,he,?_⟩
  rw [he] at h2
  apply mul_left_cancel₀ (pow_ne_zero 2 (two_unit13 (F:=F)))
  linear_combination 4*h2-12*Z.coeff 0*ht+
    ((6*W.coeff 1-U.coeff 1)*Z.coeff 0-14*Z.coeff 1)*hs+
    (6*U.coeff 1*Z.coeff 1-U.coeff 1^2*Z.coeff 0)*(zero13 (F:=F))

end ContactFlow
end MF01.LastGate
