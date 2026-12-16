import NLA.MF01.TwinsEvenRelation

/-! The left two readings and a triple zero on the right already
force the entire lower error polynomial. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {J : F[X]} {a b : F}

lemma lower_five_shape (hd : J.natDegree≤6)
    (hl : X^4∣J-(X-1)^8*(C a*X^2+C (5*a)*X^3))
    (hr : (X-1)^4∣J-X^8*(C b*(X-1)^3)) :
    J= -C a*X^2*(X-1)^3 ∧ b= -a := by
  have hm := (monic_X (R:=F)).pow 4
  have hn := (Triple.y_monic F).pow 3
  have he : J= -C a*X^2*(X-1)^3 := by
    apply Outer.agree (n:=6) (hm.mul hn) _ hd (by compute_degree;decide)
    · apply coprime01.pow.mul_dvd
      · have hx : X^4∣(X-1)^8*(C a*X^2+C (5*a)*X^3)- -C a*X^2*(X-1)^3 := by
          refine ⟨C a*(X-1)^3*(5*X^4-24*X^3+45*X^2-40*X+15),?_⟩
          simp only [map_mul,map_ofNat];ring
        convert dvd_add hl hx using 1;ring
      obtain ⟨K,hK⟩ := hr
      refine ⟨(X-1)*K+X^8*C b+C a*X^2,?_⟩
      linear_combination hK
    rw [hm.natDegree_mul hn,natDegree_X_pow,deg_right];decide
  refine ⟨he,?_⟩
  obtain ⟨K,hK⟩ := hr
  rw [he] at hK
  have ht : -C a*X^2-X^8*C b=(X-1)*K := by
    apply mul_left_cancel₀ hn.ne_zero
    linear_combination hK
  have hv := congrArg (eval (1:F)) ht
  simp only [eval_sub,eval_neg,eval_mul,eval_pow,eval_C,eval_one,eval_X,one_pow,
    mul_one,one_mul,sub_self,zero_mul] at hv
  linear_combination -hv

end MF01.LastGate.ContactLift.Ends.Twins
