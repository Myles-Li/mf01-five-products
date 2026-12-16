import NLA.MF01.JetRescale19
import NLA.MF01.JetRepeatedResidue19
import NLA.MF01.PureExcluded19

/-! From a genuine repeated-root collision to the three residual
    congruences of the checked table, with the exact parameter relation
    retained. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets
open JetRadix Bucket.Repeated

variable {V : ValuationSubring K}
local notation "π" => residue V

structure ResidualChart (V : ValuationSubring K) where
  z : V
  a : V
  b : V
  nz : z≠0
  nb : b≠0
  rz : residue V z=0
  ra : residue V a=0
  rb : residue V b=0
  relation : a*z^8*3985034625=19*b
  constraints : ∀ I : Ideal V, (∀ r ∈ I, residue V r=0) →
    Negligible (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) 20 →
    entry (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) data.r17=0 ∧
    entry (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) data.r21=0 ∧
    entry (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) data.r25=0

variable (c : CollisionInput V)

lemma local_degree : (localM c).natDegree ≤ 4 := by
  apply natDegree_reflect_le.trans
  rw [natDegree_taylor,c.degree,max_self]

lemma local_one : (localM c).coeff 0=1 := by
  rw [localM,coeff_reflect,revAt_le (by decide),Nat.sub_zero]
  have hm : (taylor (-c.z) c.m).natDegree=4 := by rw [natDegree_taylor,c.degree]
  rw [← hm,coeff_natDegree,leadingCoeff_taylor,c.monic.leadingCoeff]

lemma local_map {r : ResidueField V} (hr : c.m.map π=(X+C r)^4) :
    (localM c).map π=(1+C r*X)^4 := by
  rw [localM,← reflect_map,map_taylor,map_neg,c.collide,neg_zero,taylor_zero,hr,reflect_linear]

lemma first_local {r : ResidueField V} (hr : c.m.map π=(X+C r)^4) :
    π ((localM c).coeff 1)=4*r := by
  rw [← coeff_map,local_map c hr,show (1+C r*X)^4 =
    1+C (4*r)*X+C (6*r^2)*X^2+C (4*r^3)*X^3+C (r^4)*X^4 by
      simp only [map_mul,map_pow,map_ofNat];ring]
  norm_num only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_one,if_true,
    if_false,zero_add,add_zero]

variable [CharP (ResidueField V) 19]

theorem repeated_chart {r : ResidueField V} (hr : c.m.map π=(X+C r)^4) (hn : r≠0) :
    Nonempty (ResidualChart V) := by
  have h2 : (2:ResidueField V)≠0 := (by simpa only [map_ofNat] using ((two_unit V).map π).ne_zero)
  have h4 : (4:ResidueField V)≠0 := by rw [show (4:ResidueField V)=2*2 by norm_num];exact mul_ne_zero h2 h2
  have hunit : IsUnit ((localM c).coeff 1) := by
    apply Cubic19.unit_of_residue
    rw [first_local c hr]
    exact mul_ne_zero h4 hn
  obtain ⟨u,hu⟩ := (hunit.dvd : (localM c).coeff 1 ∣ 2)
  have hne : u≠0 := by
    intro h
    rw [h,mul_zero] at hu
    exact (two_unit V).ne_zero hu
  have hu' : 2*(r*π u)=1 := by
    have he := congrArg π hu
    rw [map_ofNat,map_mul,first_local c hr] at he
    apply mul_left_cancel₀ h2
    linear_combination -he
  let v := c.z*u
  let A := c.a*u^5
  let B := (c.b*3985034625)*u^13
  have rv : π v=0 := by simp [v,c.collide]
  have ra : π A=0 := by simp [A,c.first_vanishes]
  have rb : π B=0 := by simp [B,c.second_vanishes]
  refine ⟨⟨v,A,B,mul_ne_zero c.distance hne,?_,rv,ra,rb,?_,?_⟩⟩
  · exact mul_ne_zero (mul_ne_zero c.difference (by norm_num)) (pow_ne_zero 13 hne)
  · change c.a*u^5*(c.z*u)^8*3985034625=19*((c.b*3985034625)*u^13)
    rw [show c.a*u^5*(c.z*u)^8*3985034625=c.a*c.z^8*(3985034625*u^13) by ring,c.relation]
    ring
  intro I hI hv
  obtain ⟨s,q,l,h⟩ := original_rows c
  have he := JetRadix.Rows.rescale u h
  rw [comp_original] at he
  have hm : ((localM c).comp (C u*X)).coeff 1=2 := by rw [comp_coeff,pow_one,← hu]
  have hm' : ((localM c).comp (C u*X)).map π=(1+C (r*π u)*X)^4 := by
    rw [map_comp,local_map c hr,Polynomial.map_mul,map_C,map_X,pow_comp,add_comp,one_comp,
      mul_comp,C_comp,X_comp,← mul_assoc,← map_mul C]
  apply vanishing (Ideal.Quotient.mk I) _ (two_unit V) v A B rv ra rb hv hu'
    (comp_degree u _ (local_degree c)) _ hm hm' he
  · intro w hw
    exact hI w (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hw))
  rw [comp_coeff,local_one,pow_zero,one_mul]

end MF01.Hermite19.Jets
