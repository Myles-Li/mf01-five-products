import NLA.MF01.ContactQuarterCert
import NLA.MF01.ContactQuarterDirection
import NLA.MF01.ContactSingleEval

/-! Read the model and the factored eliminant over the whole
residue field. No enumeration of rational points is used. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
open Single Single.Model CrossLift Digits13 Digits13.Form
variable {F : Type*} [Field F] [CharP F 13] {t : F} {B E L S A : F[X]} {u : F}

def List8 (t : F) : Prop :=
  t=0 ∨ t+1=0 ∨ t=1 ∨ t+3=0 ∨ t+8=0 ∨ t+9=0 ∨ t^2+10*t+1=0

namespace Test
local notation "ι" => (algebraMap F[X] (FractionRing F[X]))
local instance : CharP (FractionRing F[X]) 13 :=
  CharP.of_ringHom_of_ne_zero ((ι).comp C) 13 (by decide)

lemma eval_oct (t : F) : poly t 0 m.b=oct t := by
  have h := oct_check.eq (ι (C t)) (ι (C 0)) (ι X)
  apply IsFractionRing.injective F[X] (FractionRing F[X])
  rw [eval_stk] at h
  rw [h]
  simp only [octic,oct,ev_mul,ev_pow,ev_sub,ev_X₃,ev_add,ev_X₁,ev_one,
    map_mul,map_pow,map_sub,map_one,map_add]

lemma eval_h (t : F) : Assign t 0 (X₃^6*(X₃-1)^6) (HR F) := by
  simp only [Assign,HR,ev_mul,ev_pow,ev_sub,ev_X₃,ev_one,map_mul,map_pow,map_sub,map_one]

lemma eval_rem (t : F) :
    HR F∣(X-1)^3*(X^6*(X+C t)^2)^2-poly t 0 m.n := by
  apply correct.remainder t 0 (eval_h t)
  simp only [Assign,ev_mul,ev_pow,ev_sub,ev_add,ev_X₃,ev_X₁,ev_one,
    map_mul,map_pow,map_sub,map_add,map_one]

lemma factors (he : ev t 0 0 target=0) : List8 t := by
  have h8 : (8:F)≠0 := by rw [show (8:F)=2^3 by ring];exact pow_ne_zero _ two_unit13
  simp only [target,ev_mul,ev_pow,ev_X₁,ev_add,ev_sub,ev_one,
    ev_num _ _ _ 3,ev_num _ _ _ 8,ev_num _ _ _ 9,ev_num _ _ _ 10] at he
  by_contra hn
  unfold List8 at hn
  push Not at hn
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hn
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero h8 (pow_ne_zero _ h1)) (pow_ne_zero _ h6))
    (pow_ne_zero _ h5)) (pow_ne_zero _ h2)) h4)
    (pow_ne_zero _ (sub_ne_zero.mpr h3))) h7) he

lemma read_test
    (h : EitherSide t (poly t 0 m.b) (poly t 0 m.sumE) (poly t 0 m.q)) :
    List8 t := by
  apply factors
  rw [← end_check.eq,ev_mul,mul_eq_zero]
  rcases h with h|h
  · left
    simp only [normal,ev_sub,ev_mul,ev_X₁,ev_num _ _ _ 3,ev_num _ _ _ 8,
      ev_num _ _ _ 2,ev_num _ _ _ 6,Model.last_read,Model.col_read]
    exact h
  right
  rw [ev_add,ev_mul,ev_mul]
  have h5 : ev t 0 0 dual5=0 := by
    simp only [dual5,ev_sub,ev_mul,Model.last_read,Model.col_read]
    exact h .fifth .skew
  have h6 : ev t 0 0 dual6=0 := by
    simp only [dual6,ev_sub,ev_mul,Model.last_read,Model.col_read]
    exact h .skew .sixth
  rw [h5,h6,mul_zero,mul_zero,zero_add]

lemma restrict {D : F[X]} (ht : t≠0) (ht' : 1+t≠0)
    (hs : S=T F*D) (hD : D=(X-1)*(X+C t)^2)
    (hb : B=oct t) (h8 : B.natDegree=8)
    (ha : Active S B D A u) (hT : Tail S B A L E)
    (hr : EitherSide t B E (L^2)) : List8 t := by
  have hn : ((X+C t)^2).eval 1≠0 := by simp [ht']
  have hx : ¬X∣D := by rw [hD,X_dvd_iff,coeff_zero_eq_eval_zero];simp [ht]
  have hN := Data.length_bound t 0 m.n correct.lengths.2.2
  have hh := ha.right_three hs hD hn hx hN (eval_rem t)
  rw [hb,← eval_oct] at h8 hT hr
  have he := scale_result (correct.columns t 0 (eval_h t)) h8 hh hT hr
  rw [mixed t 0 m m.l m.sumL correct.comL,mixed t 0 m m.e m.sumE correct.comE] at he
  obtain ⟨_,_,hq⟩ := correct.square
  rw [stk_pow t 0 hq] at he
  exact read_test he

end Test

end MF01.LastGate.ContactLift.Quarter
