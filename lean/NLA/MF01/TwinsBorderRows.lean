import NLA.MF01.TwinsComplete

/-! After two row operations the first column lies on one axis.
The other two entries of the middle column depend only on the value. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {F : Type*} [Field F] {B Z : F[X]} {a b w : F}

lemma octic7 (hb : B=X^4*(X-1)^4) : B.coeff 7= -4 := by
  rw [hb,coeff_X_pow_mul _ 4 3,show (X-1:F[X])=X+C (-1) by simp [sub_eq_add_neg],
    coeff_X_add_C_pow]
  norm_num [Nat.choose]

lemma border_rows (hb : B=X^4*(X-1)^4) (hz : Z=border a b w) (hd : Z.natDegree≤6)
    (hr : a+b+20*w=0) :
    project B Z .sixth= -a-10*w ∧
    project B Z .fifth+3*project B Z .sixth= -6*w ∧
    project B Z .skew-10*project B Z .sixth=40*w := by
  have he : rem8 B Z=Z := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),map_zero,zero_mul,sub_zero]
  simp only [project,he,octic7 hb]
  simp only [hz,border,coeff_add,coeff_C_mul_X_pow]
  norm_num
  exact ⟨by linear_combination -3*hr,by linear_combination -6*hr,by linear_combination 26*hr⟩

lemma axis_rows (hb : B=X^4*(X-1)^4) (j : F) :
    let J := C j*(X^3*(X-1)^3)
    project B J .sixth=j ∧
    project B J .fifth+3*project B J .sixth=0 ∧
    project B J .skew-10*project B J .sixth=0 := by
  have hd : (X^3*(X-1)^3:F[X]).natDegree≤6 := by compute_degree
  have he : rem8 B (X^3*(X-1)^3)=X^3*(X-1)^3 := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),map_zero,zero_mul,sub_zero]
  dsimp only
  simp only [Quarter.project_scale]
  simp only [project,he,octic7 hb,coeff_X_pow_mul _ 3 3,
    coeff_X_pow_mul _ 3 2,coeff_X_pow_mul _ 3 1,coeff_X_pow_mul _ 3 0]
  rw [show (X-1:F[X])=X+C (-1) by simp [sub_eq_add_neg]]
  simp only [coeff_X_add_C_pow]
  norm_num [Nat.choose]
  constructor <;> ring

end MF01.LastGate.ContactLift.Ends.Twins
