import NLA.MF01.ContactOrders

/-! One extra simple endpoint root leaves just three columns.
The third column can be any degree-twelve representative of the
indicated residue class. No factorization in the valuation ring. -/
open Polynomial
namespace MF01.LastGate.ContactLift
variable {F : Type*} [Field F] [CharP F 13] {U S B A D N H : F[X]} {u : F}

noncomputable def HL (F : Type*) [Field F] : F[X] := X^5*(X-1)^7
noncomputable def HR (F : Type*) [Field F] : F[X] := X^6*(X-1)^6

def Three (H N A : F[X]) : Prop :=
  ∃ r s t : F, (r≠0 ∨ s≠0 ∨ t≠0) ∧ A=C r*J F+C s*H+C t*N

omit [CharP F 13] in
lemma combine {c : F} (hh : H.natDegree=12) (ha : A.natDegree≤12)
    (hn : N.natDegree≤12) (hz : A≠0) (he : H∣A+C u*J F-C c*N) : Three H N A := by
  obtain ⟨Q,hq⟩ := he
  have h0 : Q.natDegree=0 := by
    by_cases h : Q=0
    · rw [h,natDegree_zero]
    have hd : (A+C u*J F-C c*N).natDegree≤12 :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le ha
        ((natDegree_C_mul_le _ _).trans degreeJ)) ((natDegree_C_mul_le _ _).trans hn))
    rw [hq,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<H.natDegree)) h,hh] at hd
    omega
  rw [eq_C_of_natDegree_eq_zero h0] at hq
  have h1 : A=C (-u)*J F+C (Q.coeff 0)*H+C c*N := by
    rw [map_neg]
    linear_combination hq
  refine ⟨-u,Q.coeff 0,c,?_,h1⟩
  by_contra! he
  apply hz
  rw [h1,he.1,he.2.1,he.2.2]
  simp

lemma hermite_parts : X^6∣J F ∧ (X-1)^7∣J F-1 := by
  refine ⟨dvd_sub (pow_dvd_pow _ (by decide)) (dvd_mul_right _ _),?_⟩
  rw [J,sub_right_comm,← frob13]
  exact dvd_sub (pow_dvd_pow _ (by decide)) (dvd_mul_left _ _)

lemma Active.left_three (h : Active S B D A u) (he : S=T F*D)
    (hd : D=X*U) (hu : U.eval 0≠0) (hr : ¬X-1∣D)
    (hn : N.natDegree≤12) (hm : HL F∣X*((X-1)^7*U)^2-N) : Three (HL F) N A := by
  have hi : D=X^1*U := by rw [pow_one,hd]
  obtain ⟨c,hc⟩ := h.toJet.at_zero (i:=1) le_rfl (by decide) he hi hu
  change X^5∣A-C c*X^1*((X-1)^7*U)^2 at hc
  rw [pow_one] at hc
  have h0 : A≠0 := by simpa using h.variable_gap 0
  apply combine (c:=c) (u:=u) _ h.degree hn h0
  · have hx := (pow_dvd_pow X (by decide : 5≤6)).trans (hermite_parts (F:=F)).1
    have hy : (X-1)^7∣X*((X-1)^7*U)^2 :=
      dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right _ _) (by decide)) _
    have hq : (X-1)^7∣A+C u*J F := by
      rw [show A+C u*J F=A+C u+C u*(J F-1) by ring]
      exact dvd_add (h.right_full hr) (dvd_mul_of_dvd_right hermite_parts.2 _)
    have hl : HL F∣A+C u*J F-C c*X*((X-1)^7*U)^2 := by
      apply coprime01.pow.mul_dvd
      · rw [add_sub_right_comm];exact dvd_add hc (dvd_mul_of_dvd_right hx _)
      rw [mul_assoc (C c)]
      exact dvd_sub hq (dvd_mul_of_dvd_right hy _)
    convert dvd_add hl (dvd_mul_of_dvd_right hm (C c)) using 1
    ring
  rw [HL,(monic_X.pow 5).natDegree_mul ((show (X-1:F[X]).Monic by
    simpa using monic_X_sub_C (1:F)).pow 7),natDegree_X_pow,deg_right]

lemma Active.right_three (h : Active S B D A u) (he : S=T F*D)
    (hd : D=(X-1)*U) (hu : U.eval 1≠0) (hl : ¬X∣D)
    (hn : N.natDegree≤12) (hm : HR F∣(X-1)^3*(X^6*U)^2-N) : Three (HR F) N A := by
  have hi : D=(X-1)^1*U := by rw [pow_one,hd]
  obtain ⟨c,hc⟩ := h.toJet.at_one (i:=1) le_rfl (by decide) he hi hu
  change (X-1)^6∣A+C u-C c*(X-1)^3*(X^6*U)^2 at hc
  have h0 : A≠0 := by simpa using h.variable_gap 0
  apply combine (c:=c) (u:=u) _ h.degree hn h0
  · have hy := (pow_dvd_pow _ (by decide : 6≤7)).trans (hermite_parts (F:=F)).2
    have hx : X^6∣(X-1)^3*(X^6*U)^2 :=
      dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right _ _) (by decide)) _
    have hr : HR F∣A+C u*J F-C c*(X-1)^3*(X^6*U)^2 := by
      apply coprime01.pow.mul_dvd
      · rw [mul_assoc (C c)]
        exact dvd_sub (dvd_add (h.left_full hl) (dvd_mul_of_dvd_right hermite_parts.1 _))
          (dvd_mul_of_dvd_right hx _)
      rw [show A+C u*J F=A+C u+C u*(J F-1) by ring,add_sub_right_comm]
      exact dvd_add hc (dvd_mul_of_dvd_right hy _)
    convert dvd_add hr (dvd_mul_of_dvd_right hm (C c)) using 1
    ring
  rw [HR,(monic_X.pow 6).natDegree_mul ((show (X-1:F[X]).Monic by
    simpa using monic_X_sub_C (1:F)).pow 6),natDegree_X_pow,deg_right]

end MF01.LastGate.ContactLift
