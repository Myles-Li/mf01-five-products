import NLA.MF01.ContactThree

/-! For a double root at zero the gap belongs to a four-dimensional
space. Cover it by the pencil of three-dimensional spaces and the
member at infinity. Only the nonzero linear coefficient is divided out. -/
open Polynomial
namespace MF01.LastGate.ContactLift
variable {F : Type*} [Field F] [CharP F 13] {S B A D H N : F[X]} {u t : F}

omit [CharP F 13] in
lemma three_of_eq {x y z : F} (hn : A≠0)
    (he : A=C x*J F+C y*H+C z*N) : Three H N A := by
  refine ⟨x,y,z,?_,he⟩
  by_contra! h
  rw [he,h.1,h.2.1,h.2.2] at hn
  simp at hn

noncomputable def H3 (F : Type*) [Field F] : F[X] := X^3*(X-1)^7
noncomputable def H4 (b : F) : F[X] := X^4*(X-1)^7*(1+C b*X)

omit [CharP F 13] in
lemma pencil (hh : H3 F∣A+C u*J F) (ha : A.natDegree≤12) (hn : A≠0) :
    (∃ b, Three (H3 F) (H4 b) A) ∨ Three (H3 F) (HL F) A := by
  obtain ⟨Q,hq⟩ := hh
  have hs : (H3 F).natDegree=10 := by
    rw [H3,(monic_X.pow 3).natDegree_mul ((show (X-1:F[X]).Monic by
      simpa using monic_X_sub_C (1:F)).pow 7),natDegree_X_pow,deg_right]
  have h2 : Q.natDegree≤2 := by
    by_cases hz : Q=0
    · simp [hz]
    have hd := natDegree_add_le_of_degree_le ha ((natDegree_C_mul_le (u:F) _).trans degreeJ)
    rw [hq,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<(H3 F).natDegree)) hz,hs] at hd
    omega
  have he := Q.as_sum_range_C_mul_X_pow' (by omega : Q.natDegree<3)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,mul_one,zero_add] at he
  have hu : A=C (-u)*J F+H3 F*(C (Q.coeff 0)+C (Q.coeff 1)*X+C (Q.coeff 2)*X^2) := by
    rw [map_neg,← he,← hq]
    ring
  by_cases hv : Q.coeff 1=0
  · right
    refine three_of_eq (x:=-u) (y:=Q.coeff 0) (z:=Q.coeff 2) hn ?_
    rw [hu,hv,map_zero,HL,H3]
    ring
  left
  refine ⟨Q.coeff 2/Q.coeff 1,three_of_eq (x:=-u) (y:=Q.coeff 0) (z:=Q.coeff 1) hn ?_⟩
  have hq2 : C (Q.coeff 1)*C (Q.coeff 2/Q.coeff 1)=C (Q.coeff 2) := by
    rw [← map_mul,mul_div_cancel₀ _ hv]
  rw [hu,H3,H4]
  linear_combination -X^5*(X-1)^7*hq2

lemma quadratic_units (ht : t^2-2*t+7=0) : t≠0 ∧ 1+t≠0 := by
  constructor
  · intro h
    rw [h] at ht
    norm_num at ht
    exact (by decide : ¬13∣7) ((CharP.cast_eq_zero_iff F 13 7).mp (by exact_mod_cast ht))
  intro h
  rw [show t= -1 by linear_combination h] at ht
  norm_num at ht
  exact (by decide : ¬13∣10) ((CharP.cast_eq_zero_iff F 13 10).mp (by exact_mod_cast ht))

lemma Active.double_left (h : Active S B D A u) (he : S=T F*D)
    (hd : D=X^2*(X+C t)) (ht : t^2-2*t+7=0) :
    (∃ b, Three (H3 F) (H4 b) A) ∨ Three (H3 F) (HL F) A := by
  obtain ⟨h0,h1⟩ := quadratic_units ht
  have hu : eval (0:F) (X+C t)≠0 := by simpa using h0
  obtain ⟨c,hc⟩ := h.toJet.at_zero (i:=2) (by decide) (by decide) he hd hu
  change X^4∣A-C c*X^3*((X-1)^7*(X+C t))^2 at hc
  have hl : X^3∣A := (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mp
    ((pow_dvd_pow _ (by decide : 3≤4)).trans hc)
  have hr : ¬ X-1∣D := by
    rw [← map_one C,dvd_iff_isRoot,IsRoot,hd]
    simpa using h1
  apply pencil (u:=u) _ h.degree (by simpa using h.variable_gap 0)
  apply coprime01.pow.mul_dvd
  · exact dvd_add hl (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by decide : 3≤6)).trans hermite_parts.1) _)
  rw [show A+C u*J F=A+C u+C u*(J F-1) by ring]
  exact dvd_add (h.right_full hr) (dvd_mul_of_dvd_right hermite_parts.2 _)

end MF01.LastGate.ContactLift
