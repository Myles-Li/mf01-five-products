import NLA.MF01.JetEvenSquareResidue19
import NLA.MF01.JetExcludeRepeated19

/-! From a genuine even-square collision to the three residual
    congruences of the checked table, with the exact parameter relation
    retained. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets.Even
open JetRadix Bucket.EvenSquare

variable {V : ValuationSubring K}
local notation "π" => residue V

structure Case (V : ValuationSubring K) where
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
    Negligible (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) 27 →
    entry (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) data.r17=0 ∧
    entry (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) data.r21=0 ∧
    entry (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) data.r25=0

variable (c : CollisionInput V)

lemma local_map_sq {r : ResidueField V} (hr : c.m.map π=(X^2+C r)^2) :
    (localM c).map π=(1+C r*X^2)^2 := by
  have he : reflect 2 (X^2+C r)=1+C r*X^2 := by
    ext i
    rw [coeff_reflect,coeff_add,coeff_X_pow,coeff_C,coeff_add,coeff_one,coeff_C_mul_X_pow]
    by_cases hi : i≤2
    · rw [revAt_le hi]
      have h : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases h with rfl|rfl|rfl <;> norm_num
    rw [revAt_eq_self_of_lt (by omega)]
    simp [show i≠0 by omega,show i≠2 by omega]
  have hd : (X^2+C r).natDegree ≤ 2 := by compute_degree!
  rw [localM,← reflect_map,map_taylor,map_neg,c.collide,neg_zero,taylor_zero,hr,sq (X^2+C r),sq (1+C r*X^2),
    show (4:ℕ)=2+2 by rfl,reflect_mul _ _ hd hd,he]

lemma second_local {r : ResidueField V} (hr : c.m.map π=(X^2+C r)^2) :
    π ((localM c).coeff 2)=2*r := by
  rw [← coeff_map,local_map_sq c hr,show (1+C r*X^2)^2 =
    1+C (2*r)*X^2+C (r^2)*X^4 by simp only [map_mul,map_pow,map_ofNat];ring]
  norm_num only [coeff_add,coeff_C_mul_X_pow,coeff_one,if_true,if_false,zero_add,add_zero]

variable [CharP (ResidueField V) 19]

theorem square_chart {r : ResidueField V} (hr : c.m.map π=(X^2+C r)^2) (hn : r≠0) :
    Nonempty (Case V) := by
  have h2 : (2:ResidueField V)≠0 := (by simpa only [map_ofNat] using ((two_unit V).map π).ne_zero)
  have hunit : IsUnit ((localM c).coeff 2) := by
    apply Cubic19.unit_of_residue
    rw [second_local c hr]
    exact mul_ne_zero h2 hn
  obtain ⟨s,hs⟩ := (hunit.dvd : (localM c).coeff 2 ∣ 2)
  obtain ⟨u,hu⟩ := Cubic19.value_root s (n:=2) (by decide)
  rw [← hu] at hs
  have hne : u≠0 := by
    intro h
    rw [h,zero_pow (by decide),mul_zero] at hs
    exact (two_unit V).ne_zero hs
  have hu' : r*(π u)^2=1 := by
    have he := congrArg π hs
    rw [map_ofNat,map_mul,second_local c hr,map_pow] at he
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
  have hm : ((localM c).comp (C u*X)).coeff 2=2 := by rw [comp_coeff,← hs]
  have hm' : ((localM c).comp (C u*X)).map π=(1+X^2)^2 := by
    rw [map_comp,local_map_sq c hr,Polynomial.map_mul,map_C,map_X,pow_comp,add_comp,one_comp,
      mul_comp,C_comp,pow_comp,X_comp,mul_pow,← mul_assoc,← map_pow C,← map_mul C,hu',map_one,one_mul]
  apply vanishing (Ideal.Quotient.mk I) _ (two_unit V) v A B rv ra rb hv
    (comp_degree u _ (local_degree c)) _ hm hm' he
  · intro w hw
    exact hI w (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hw))
  rw [comp_coeff,local_one,pow_zero,one_mul]

end MF01.Hermite19.Jets.Even
