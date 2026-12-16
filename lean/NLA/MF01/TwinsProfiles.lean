import NLA.MF01.TwinsForms

/-! The normalized upper and lower errors each lie on one line,
even when either scale is attained only on a deeper layer. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins

lemma multiply_condition {F : Type*} [Field F] {D P Q R : F[X]} (a : F)
    (h : D∣P-Q*R) : D∣C a*P-Q*(C a*R) := by
  convert dvd_mul_of_dvd_right h (C a) using 1;ring

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

namespace Chart
variable (z : Chart r)

lemma scaledTL : X^6∣C (π z.a)*r.upper.T.map π := by
  have h := z.highL.support
  rwa [Polynomial.map_mul,Polynomial.map_C] at h

lemma scaledTR : (X-1)^6∣C (π z.a)*r.upper.D.map π := by
  have h := z.highR.support
  rw [map_taylor,map_one,Polynomial.map_mul,Polynomial.map_C] at h
  exact Local.shift.mpr h

lemma scaledDL : X^3∣C (π z.b)*r.lower.T.map π := by
  have h := z.lowL.support
  rwa [Polynomial.map_mul,Polynomial.map_C] at h

lemma scaledDR : (X-1)^3∣C (π z.b)*r.lower.D.map π := by
  have h := z.lowR.support
  rw [map_taylor,map_one,Polynomial.map_mul,Polynomial.map_C] at h
  exact Local.shift.mpr h

lemma shapeA [CharP (ResidueField V) 13] :
    π z.a*π f.u=0 ∧ ∃ H, C (π z.a)*f.A.map π=C H*(X^6*(X-1)^6) := by
  apply upper_form ((natDegree_C_mul_le _ _).trans f.degree)
  · have hx := (pow_dvd_pow _ (by decide : 6≤8)).trans (multiply_condition (π z.a) r.upperL)
    exact (dvd_sub_left (dvd_mul_of_dvd_right z.scaledTL _)).mp hx
  · have hy := (pow_dvd_pow _ (by decide : 6≤8)).trans (multiply_condition (π z.a) r.upperR)
    rw [map_mul,← mul_add]
    exact (dvd_sub_left (dvd_mul_of_dvd_right z.scaledTR _)).mp hy
  rw [coeff_C_mul,coeff_C_mul,f.skew];ring

lemma shapeJ : ∃ j, C (π z.b)*f.J.map π=C j*(X^3*(X-1)^3) := by
  apply lower_form ((natDegree_C_mul_le _ _).trans f.degreeJ)
  · have hx := (pow_dvd_pow _ (by decide : 3≤4)).trans (multiply_condition (π z.b) r.lowerL)
    exact (dvd_sub_left (dvd_mul_of_dvd_right z.scaledDL _)).mp hx
  have hy := (pow_dvd_pow _ (by decide : 3≤4)).trans (multiply_condition (π z.b) r.lowerR)
  exact (dvd_sub_left (dvd_mul_of_dvd_right z.scaledDR _)).mp hy

lemma delayed [CharP (ResidueField V) 13] : ∃ q, c.θ=z.t^10*q ∧ π q=0 := by
  refine ⟨z.a*f.u,?_,by rw [map_mul];exact z.shapeA.1⟩
  rw [f.value,z.upper];ring

end Chart
end MF01.LastGate.ContactLift.Ends.Twins
