import NLA.MF01.TwinsTwoTest

/-! Two exact projected rows for each outer column, with arbitrary
coefficients. The linear combination on the square column always vanishes. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {B L D : F[X]} {h x : F}

lemma even_square_rows (hb : B=X^4*(X-1)^4) (hl : L=(X-1)^2*(C h*X^2+C x)) :
    project B (L^2) .sixth=2*h*x ∧ project B (L^2) .fifth= -8*h*x := by
  have he : L^2=C (h^2)*B+C (2*h*x)*((X-1)^4*X^2)+C (x^2)*(X-1)^4 := by
    rw [hl,hb];simp only [map_mul,map_pow,map_ofNat];ring
  have hu : (X-1:F[X])=X+C (-1) := by simp [sub_eq_add_neg]
  have h8 : (L^2).coeff 8=h^2 := by
    rw [he,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,hb,
      mul_comm (X^4),coeff_mul_X_pow _ 4 4,coeff_mul_X_pow _ 2 6,hu]
    simp only [coeff_X_add_C_pow]
    norm_num [Nat.choose]
  have hr : rem8 B (L^2)=C (2*h*x)*((X-1)^4*X^2)+C (x^2)*(X-1)^4 := by
    rw [rem8,h8,he];ring
  simp only [project,hr,coeff_add,coeff_C_mul,coeff_mul_X_pow _ 2 4,
    coeff_mul_X_pow _ 2 3,hu,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  all_goals ring

lemma even_first_rows (B : F[X]) (hd : D= -C x*X^2*(X-1)^3) :
    project B D .sixth=0 ∧ project B D .fifth= -x := by
  have hn : D.natDegree≤5 := by rw [hd];compute_degree
  have hh : rem8 B D=D := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 5<8)),map_zero,
      zero_mul,sub_zero]
  simp only [project,hh]
  refine ⟨coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 5<6)),?_⟩
  rw [hd,mul_assoc,mul_comm (X^2),neg_mul,coeff_neg,coeff_C_mul,coeff_mul_X_pow _ 2 3,
    show (X-1:F[X])=X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
  norm_num

end MF01.LastGate.ContactLift.Ends.Twins
