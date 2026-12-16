import NLA.MF01.TwinsPureLeft

/-! Seven Taylor coefficients determine the first column and hence
the missing right cubic. Integer lifts avoid a characteristic split. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom

variable {F : Type*} [Field F] {J : F[X]} {a b c : F}

noncomputable def pureDir (a b : F) :=
  -C a*(X-1)^3*(1+6*X+16*X^2)+C b*X^4*(X-1)^2

lemma pure_shape (hd : J.natDegree≤6)
    (hl : X^4∣J-(X-1)^8*(C a+C (11*a)*X+C (61*a)*X^2+C (205*a)*X^3))
    (hr : (X-1)^4∣J-X^8*(C b*(X-1)^2+C c*(X-1)^3)) :
    J=pureDir a b ∧ c= -23*a-4*b := by
  have hm := (monic_X (R:=F)).pow 4
  have hn := (Triple.y_monic F).pow 3
  obtain ⟨K,hK⟩ := hr
  have he : J=pureDir a b := by
    apply Outer.agree (n:=6) (hm.mul hn) _ hd (by unfold pureDir;compute_degree)
    · apply coprime01.pow.mul_dvd
      · obtain ⟨L,hL⟩ := hl
        refine ⟨L+C a*(X-1)^3*(520-1494*X+1756*X^2-964*X^3+205*X^4)-C b*(X-1)^2,?_⟩
        unfold pureDir
        simp only [map_mul,map_ofNat] at hL
        linear_combination hL
      refine ⟨(X-1)*K+X^8*C c+C a*(1+6*X+16*X^2)+C b*X^4*(X^3+X^2+X+1),?_⟩
      unfold pureDir
      linear_combination hK
    rw [hm.natDegree_mul hn,natDegree_X_pow,deg_right];decide
  refine ⟨he,?_⟩
  rw [he,pureDir] at hK
  have ht : -C a*(1+6*X+16*X^2)-C b*X^4*(X^3+X^2+X+1)-X^8*C c=(X-1)*K := by
    apply mul_left_cancel₀ hn.ne_zero
    linear_combination hK
  have hv := congrArg (eval (1:F)) ht
  simp only [eval_sub,eval_neg,eval_mul,eval_add,eval_pow,eval_C,eval_one,eval_X,eval_ofNat,
    one_pow,mul_one,one_mul,sub_self,zero_mul] at hv
  linear_combination -hv

lemma pure_rows {B : F[X]} (hb : B=X^4*(X-1)^4) (a b : F) :
    project B (pureDir a b) .sixth=b ∧
    project B (pureDir a b) .fifth= -16*a-2*b ∧
    project B (pureDir a b) .skew=106*a+4*b := by
  have h7 : B.coeff 7= -4 := by
    rw [hb,mul_comm,coeff_mul_X_pow _ 4 3,
      show (X-1:F[X])=X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
    norm_num [Nat.choose]
  have h : (pureDir a b).natDegree≤6 := by unfold pureDir;compute_degree
  have hh : rem8 B (pureDir a b)=pureDir a b := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 6<8)),map_zero,
      zero_mul,sub_zero]
  have he : pureDir a b=C a+C (3*a)*X+C a*X^2-C (31*a)*X^3+
      C (42*a+b)*X^4+C (-16*a-2*b)*X^5+C b*X^6 := by
    unfold pureDir;simp only [map_mul,map_sub,map_add,map_neg,map_ofNat];ring
  simp only [project,hh,h7]
  rw [he]
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X,coeff_C]
  norm_num [coeff_X_pow]
  all_goals ring

end MF01.LastGate.ContactLift.Ends.Twins
