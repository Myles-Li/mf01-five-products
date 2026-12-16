import NLA.MF01.JetAxialQB19
import NLA.MF01.JetSplitInput19

/-! Two rational tables solved independently and then combined.
    The second table handles q=z^19 together with beta to order 3. -/
open Polynomial
namespace MF01.JetRadix.Axial

abbrev Select := Tables → Seq

set_option maxRecDepth 12000

lemma az_fixed : azSystem.normal 9 4 az.m ∧ coeffs 4 az.m=coeffs 0 az.m := by
  unfold System.normal
  decide +kernel

lemma qb_fixed : qbSystem.normal 3 4 qb.m ∧ coeffs 4 qb.m=coeffs 0 qb.m := by
  unfold System.normal
  decide +kernel

lemma only : onlyConstants az.r17=true ∧ onlyConstants qb.r17=true := by decide +kernel

variable {R : Type*} [CommRing R] (z a b u v : R)

noncomputable def outer (s : Select) := sum z a 0 9 (s az)*C u
noncomputable def inner (s : Select) := sum (z^19) b 0 3 (s qb)*C v
noncomputable def joint (s : Select) :=
  outer z a u s+inner z b v s-outer 0 0 u s

lemma outer_rows (hu : u*(az.d:R)=1) (h : EvenNegligible z a 9) :
    Rows 1 (sum z a 0 9 (endpoint 9)*outer z a u Tables.m+fixedPoly z a)
      (outer z a u Tables.s) (outer z a u Tables.b) (outer z a u Tables.l)
      (C ((outer z a u Tables.r17).coeff 0)*X^17)
      ((outer z a u Tables.r21).coeff 0) ((outer z a u Tables.r25).coeff 0) := by
  have he := (azSystem.rows z a 0 (h.kills z a) az_support az_checked).unit hu
  change Rows 1
    ((sum z a 0 9 (endpoint 9)*sum z a 0 9 az.m+
        sum z a 0 9 (correction 9 false)*C (az.d:R))*C u) _ _ _
    (sum z a 0 9 az.r17*X^17*C u)
    ((sum z a 0 9 az.r21).coeff 0*u) ((sum z a 0 9 az.r25).coeff 0*u) at he
  have hd : C (az.d:R)*C u=1 := by rw [← map_mul,mul_comm,hu,map_one]
  rw [small_fixed z a (by decide) h,add_mul,mul_assoc,mul_assoc (fixedPoly _ _),hd,mul_one,
    sum_const z a 0 9 only.1,mul_right_comm (C _),← map_mul] at he
  unfold outer
  rw [coeff_mul_C,coeff_mul_C,coeff_mul_C]
  exact he

lemma inner_base (q b : R) :
    sum q b 0 3 qbSystem.base=1+C (-2*q)*X^19 ∧
    sum q b 0 3 qbSystem.extra=C b*X^13 := by
  norm_num [JetRadix.sum,JetRadix.apply,qbSystem,List.getD,JetRadix.eval,JetRadix.val,
    Finset.sum_range_succ,← C_mul_X_pow_eq_monomial]
  ring

lemma inner_rows (hv : v*(qb.d:R)=1) (h : Negligible (z^19) b 0 3) :
    Rows 1 ((1+C (-2*z^19)*X^19)*inner z b v Tables.m+C b*X^13)
      (inner z b v Tables.s) (inner z b v Tables.b) (inner z b v Tables.l)
      (C ((inner z b v Tables.r17).coeff 0)*X^17)
      ((inner z b v Tables.r21).coeff 0) ((inner z b v Tables.r25).coeff 0) := by
  have he := (qbSystem.rows (z^19) b 0 (h.kills _ _ _) qb_support qb_checked).unit hv
  change Rows 1
    ((sum (z^19) b 0 3 qbSystem.base*sum (z^19) b 0 3 qb.m+
        sum (z^19) b 0 3 qbSystem.extra*C (qb.d:R))*C v) _ _ _
    (sum (z^19) b 0 3 qb.r17*X^17*C v)
    ((sum (z^19) b 0 3 qb.r21).coeff 0*v) ((sum (z^19) b 0 3 qb.r25).coeff 0*v) at he
  have hd : C (qb.d:R)*C v=1 := by rw [← map_mul,mul_comm,hv,map_one]
  rw [(inner_base _ _).1,(inner_base _ _).2,add_mul,mul_assoc,mul_assoc (C b*X^13),hd,mul_one,
    sum_const (z^19) b 0 3 only.2,mul_right_comm (C _),← map_mul] at he
  unfold inner
  rw [coeff_mul_C,coeff_mul_C,coeff_mul_C]
  exact he

structure Fits (z a b t : R) : Prop where
  outer : EvenNegligible z a 9
  inner : Negligible (z^19) b 0 3
  hz : t*z*19=0
  ha : t*a=0
  hq : t∣z^19
  hb : t∣b

lemma joint_rows {t : R} (hu : u*(az.d:R)=1) (hv : v*(qb.d:R)=1) (h : Fits z a b t) :
    Rows 1 (original z a b (joint z a b u v Tables.m))
      (joint z a b u v Tables.s) (joint z a b u v Tables.b) (joint z a b u v Tables.l)
      (C ((joint z a b u v Tables.r17).coeff 0)*X^17)
      ((joint z a b u v Tables.r21).coeff 0) ((joint z a b u v Tables.r25).coeff 0) := by
  obtain ⟨h0,hm,hs,hb,hl,_⟩ := az_support
  obtain ⟨_,gm,gs,gb,gl,_⟩ := qb_support
  have sp {x y : Seq} (hx : valid true 9 x) (hy : valid false 3 y)
      (he : matches0 az.d qb.d x y) := splice_sum hu hv hx hy he h.hz h.ha h.hq h.hb
  have hz : EvenNegligible (0:R) 0 9 := by
    refine ⟨fun i j _ hj => ?_,by norm_num⟩
    rw [zero_pow hj.ne',mul_zero]
  have he := (outer_rows z a u hu h.outer).splice (inner_rows z b v hv h.inner)
    (outer_rows 0 0 u hu hz) (sp hs gs same.2.1) (sp hb gb same.2.2.1) (sp hl gl same.2.2.2)
  have hp := (splice_end z a t h0 h.hz h.ha h.hq).product (sp hm gm same.1)
  have ho : fixedPoly (0:R) 0=0 := by simp [fixedPoly]
  rw [ho,add_zero,endpoint_origin] at he
  have hP : original z a b (joint z a b u v Tables.m)=
      sum z a 0 9 (endpoint 9)*outer z a u Tables.m+fixedPoly z a+
      ((1+C (-2*z^19)*X^19)*inner z b v Tables.m+C b*X^13)-1*outer 0 0 u Tables.m := by
    rw [original,small_base z a (by decide) h.outer.2]
    unfold joint outer inner
    simp only [show azSystem.data=az from rfl,show qbSystem.data=qb from rfl] at hp
    linear_combination hp
  rw [hP]
  unfold joint
  rw [coeff_sub,coeff_add,coeff_sub,coeff_add,coeff_sub,coeff_add,map_sub,map_add,sub_mul,add_mul _ _ (X^17)]
  exact he

end MF01.JetRadix.Axial
