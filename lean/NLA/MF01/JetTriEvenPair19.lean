import NLA.MF01.JetTriEvenCheck19
import NLA.MF01.JetTriSplice19

open Polynomial
namespace MF01.JetRadix.Tri.Even
open Hermite19.Jets.Cubic

abbrev Select := Tri.System → Tri Seq

set_option maxRecDepth 12000

lemma same : matches3 az.d qb.d az.m qb.m ∧ matches3 az.d qb.d az.s qb.s ∧
    matches3 az.d qb.d az.b qb.b ∧ matches3 az.d qb.d az.l qb.l := by
  unfold matches3 matches0
  decide +kernel

lemma only : constant3 az.r19 ∧ constant3 qb.r19 := by
  unfold constant3
  decide +kernel

variable {R : Type*} [CommRing R] (z a b v u w : R)

noncomputable def outer (s : Select) := total z a 0 v 5 (s az)*C u
noncomputable def inner (s : Select) := total (z^19) b 0 v 1 (s qb)*C w
noncomputable def joint (s : Select) := outer z a v u s+inner z b v w s-outer 0 0 v u s

lemma outer_rows (hr : relation v) (hu : u*(az.d:R)=1) (h : EvenNegligible z a 5) :
    Rows 1 (sum z a 0 5 (Axial.endpoint 5)*outer z a v u System.m+fixedPoly z a)
      (outer z a v u System.s) (outer z a v u System.b) (outer z a v u System.l)
      (C ((outer z a v u System.r19).coeff 0)*X^19)
      ((outer z a v u System.r21).coeff 0) ((outer z a v u System.r25).coeff 0) := by
  have he := az.scaled z a 0 v hr (h.kills z a) az_support hu az_main az_rest
  rw [show az.extra=Axial.correction 5 false from rfl,small_fixed z a (by decide) h,
    total_const z a 0 v only.1,mul_right_comm (C _),← map_mul] at he
  unfold outer
  rw [coeff_mul_C,coeff_mul_C,coeff_mul_C]
  exact he

lemma inner_base (q b : R) :
    sum q b 0 1 qb.base=1+C (-2*q)*X^19 ∧ sum q b 0 1 qb.extra=C b*X^13 := by
  norm_num [JetRadix.sum,JetRadix.apply,qb,List.getD,JetRadix.eval,JetRadix.val,
    Finset.sum_range_succ,← C_mul_X_pow_eq_monomial]
  ring

lemma inner_rows (hr : relation v) (hw : w*(qb.d:R)=1) (h : Negligible (z^19) b 0 1) :
    Rows 1 ((1+C (-2*z^19)*X^19)*inner z b v w System.m+C b*X^13)
      (inner z b v w System.s) (inner z b v w System.b) (inner z b v w System.l)
      (C ((inner z b v w System.r19).coeff 0)*X^19)
      ((inner z b v w System.r21).coeff 0) ((inner z b v w System.r25).coeff 0) := by
  have he := qb.scaled (z^19) b 0 v hr (h.kills _ _ _) qb_support hw qb_main qb_rest
  rw [(inner_base _ _).1,(inner_base _ _).2,
    total_const (z^19) b 0 v only.2,mul_right_comm (C _),← map_mul] at he
  unfold inner
  rw [coeff_mul_C,coeff_mul_C,coeff_mul_C]
  exact he

structure Fits (z a b t : R) : Prop where
  outer : EvenNegligible z a 5
  inner : Negligible (z^19) b 0 1
  hz : t*z*19=0
  ha : t*a=0
  hq : t∣z^19
  hb : t∣b

lemma joint_rows {t : R} (hr : relation v)
    (hu : u*(az.d:R)=1) (hw : w*(qb.d:R)=1) (h : Fits z a b t) :
    Rows 1 (original z a b (joint z a b v u w System.m))
      (joint z a b v u w System.s) (joint z a b v u w System.b) (joint z a b v u w System.l)
      (C ((joint z a b v u w System.r19).coeff 0)*X^19)
      ((joint z a b v u w System.r21).coeff 0) ((joint z a b v u w System.r25).coeff 0) := by
  obtain ⟨h0,hm,hs,hb,hl,_⟩ := az_support
  obtain ⟨_,gm,gs,gb,gl,_⟩ := qb_support
  have sp {x y : Tri Seq} (hx : valid3 true 5 x) (hy : valid3 false 1 y)
      (he : matches3 az.d qb.d x y) := splice_total v hu hw hx hy he h.hz h.ha h.hq h.hb
  have hz : EvenNegligible (0:R) 0 5 := by
    refine ⟨fun i j _ hj => ?_,by norm_num⟩
    rw [zero_pow hj.ne',mul_zero]
  have he := (outer_rows z a v u hr hu h.outer).splice (inner_rows z b v w hr hw h.inner)
    (outer_rows 0 0 v u hr hu hz) (sp hs gs same.2.1) (sp hb gb same.2.2.1) (sp hl gl same.2.2.2)
  have hp := (splice_end z a t h0 h.hz h.ha h.hq).product (sp hm gm same.1)
  have ho : fixedPoly (0:R) 0=0 := by simp [fixedPoly]
  rw [ho,add_zero,endpoint_origin] at he
  have hP : original z a b (joint z a b v u w System.m)=
      sum z a 0 5 (Axial.endpoint 5)*outer z a v u System.m+fixedPoly z a+
      ((1+C (-2*z^19)*X^19)*inner z b v w System.m+C b*X^13)-1*outer 0 0 v u System.m := by
    rw [original,small_base z a (by decide) h.outer.2]
    unfold joint outer inner
    linear_combination hp
  rw [hP]
  unfold joint
  rw [coeff_sub,coeff_add,coeff_sub,coeff_add,coeff_sub,coeff_add,map_sub,map_add,
    sub_mul,add_mul _ _ (X^19)]
  exact he

end MF01.JetRadix.Tri.Even
