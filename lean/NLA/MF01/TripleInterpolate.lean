import NLA.MF01.TripleFinalCuts

/-! Determine the degree-six remainder and its compatible endpoint
value using the two complementary Taylor conditions. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F] [CharP F 13] {Z : F[X]} {w d : F}

noncomputable def patternF (F : Type*) [Field F] : F[X] :=
  X^3*(8*X^3+X^2+6*X+7)

lemma patternF_fit : (X-1)^5∣patternF F+3-X^12*patternK F := by
  have ha : (X-1)^5∣X*(patternF F+3)-patternK F := by
    refine ⟨8*X^2+41*X+131,?_⟩
    have he : (13:F[X])=0 := by rw [← map_ofNat (C : F →+* F[X]),Outer.thirteen,map_zero]
    simp only [patternF,patternK,map_ofNat]
    linear_combination (25*X^4-71*X^3+84*X^2-46*X+9)*he
  have hb : (X-1:F[X])^5∣X^13-1 := by rw [← frob13];exact pow_dvd_pow _ (by decide)
  convert dvd_sub (dvd_mul_of_dvd_right ha (X^12))
    (dvd_mul_of_dvd_left hb (patternF F+3)) using 1
  ring

lemma no_kernel (hd : Z.natDegree≤6) (hx : X^3∣Z) (hy : (X-1)^5∣Z+C w) :
    Z=0 ∧ w=0 := by
  have hz := shape hd hx ((pow_dvd_pow _ (by decide : 4≤5)).trans hy)
  have he : (X-1)^5∣(X-1)^4*(C w*(1+4*X+10*X^2)) := by
    convert hy using 1;rw [hz];unfold v;ring
  rw [show (5:ℕ)=4+1 by decide,pow_add,pow_one,mul_dvd_mul_iff_left (pow_ne_zero 4 one_ne_X),
    ← map_one (C : F →+* F[X]),dvd_iff_isRoot,IsRoot] at he
  have hw : w*2=0 := by
    simp only [eval_mul,eval_add,eval_C,eval_pow,eval_X,eval_ofNat] at he
    linear_combination he-w*(Outer.thirteen (R:=F))
  have he' := (mul_eq_zero.mp hw).resolve_right two_unit13
  exact ⟨by rw [hz,he',map_zero,zero_mul],he'⟩

lemma interpolate (hd : Z.natDegree≤6) (hx : X^3∣Z)
    (hy : (X-1)^5∣Z+C w-C d*X^12*patternK F) :
    Z=C d*patternF F ∧ w=3*d := by
  have hn : (Z-C d*patternF F).natDegree≤6 :=
    (natDegree_sub_le _ _).trans (max_le hd
      ((natDegree_C_mul_le _ _).trans (by unfold patternF;compute_degree)))
  have h1 : X^3∣Z-C d*patternF F :=
    dvd_sub hx (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have h2 : (X-1)^5∣Z-C d*patternF F+C (w-3*d) := by
    rw [map_sub,map_mul,map_ofNat]
    convert dvd_sub hy (dvd_mul_of_dvd_right patternF_fit (C d)) using 1
    ring
  obtain ⟨h3,h4⟩ := no_kernel hn h1 h2
  exact ⟨sub_eq_zero.mp h3,sub_eq_zero.mp h4⟩

end MF01.LastGate.ContactLift.Ends.Triple
