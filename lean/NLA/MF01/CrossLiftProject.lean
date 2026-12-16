import NLA.MF01.CrossLiftLinear
import NLA.MF01.CrossLiftDisc

/-! Evaluate a two-row minor of the J and D² columns. -/
open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] [CharP F 13]
variable {z : F} {D S B L E : F[X]}

noncomputable def transverse (D S B : F[X]) :=
  project B (B^2-S) .skew-project B (B^2-S) .sixth*project B (D^2) .skew

omit [CharP F 13] in
lemma low_rem {P : F[X]} (hp : P.natDegree≤6) (B : F[X]) : rem8 B P=P := by
  rw [rem8,coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by decide : 6<8)),map_zero,zero_mul,sub_zero]

namespace Face
variable (h : Face z D S B L E)
include h

omit [CharP F 13] in
lemma degM : (D^2).natDegree=6 := by rw [natDegree_pow,h.degree]

omit [CharP F 13] in
lemma topM : (D^2).coeff 6=1 := by rw [← h.degM,(h.monic.pow 2).coeff_natDegree]

omit [CharP F 13] in
lemma skewM :
    project B (D^2) .skew=4*(D.coeff 2*D.coeff 1+D.coeff 0)-
      B.coeff 7*(D.coeff 2^2+2*D.coeff 1) := by
  have ht := h.monic.coeff_natDegree
  rw [h.degree] at ht
  have h4 := coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by decide : 3<4))
  rw [project,low_rem h.degM.le,sq D,Centered.coeff_conv,Centered.coeff_conv]
  norm_num [Finset.sum_range_succ,ht,h4]
  ring

lemma linear (hl : line (D.coeff 2) (D.coeff 1) (D.coeff 0)=0) :
    Linear (reflect 8 B) (D.coeff 2) (D.coeff 1) := by
  have hh := rev_sq h.rows.degB (by decide : 10≤8+8) h.rows.degJ
  rw [h.sq_root,reflect_mul _ _ (natDegree_X_pow 13).le h.degree.le,rev_power,one_mul] at hh
  have he : D.coeff 0= -2*(D.coeff 2)^3-4*D.coeff 2*D.coeff 1 := by
    unfold line at hl
    linear_combination 2*hl-D.coeff 0*(zero13 (F:=F))
  refine ⟨?_,natDegree_reflect_le.trans (max_le le_rfl h.rows.degB),?_,?_,?_,?_⟩
  · rw [coeff_reflect,revAt_le (by decide : 0≤8)]
    exact h.rows.topB
  · rw [coeff_dvd_sub hh (by decide : 1<10),coeff_reflect,revAt_le (by decide : 1≤3)]
  · rw [coeff_dvd_sub hh (by decide : 2<10),coeff_reflect,revAt_le (by decide : 2≤3)]
  · rw [coeff_dvd_sub hh (by decide : 3<10),coeff_reflect,revAt_le (by decide : 3≤3),
      Nat.sub_self,he]
  intro i hi hi'
  rw [coeff_dvd_sub hh (by omega : i<10)]
  exact coeff_eq_zero_of_natDegree_lt (natDegree_reflect_le.trans_lt
    (max_lt hi (h.degree.trans_lt hi)))

lemma transverse_line (hl : line (D.coeff 2) (D.coeff 1) (D.coeff 0)=0) :
    transverse D S B=5*D.coeff 2^13 := by
  have hs : (reflect 8 B)^2=reflect 16 (B^2) := by
    rw [sq,sq,reflect_mul _ _ h.rows.degB h.rows.degB]
  have hj (i : ℕ) (hi : i≤6) :
      (B^2-S).coeff i=((reflect 8 B)^2).coeff (16-i) := by
    rw [coeff_sub,h.sq_root,coeff_X_pow_mul',if_neg (by omega),sub_zero,hs,
      coeff_reflect,revAt_le (by omega),Nat.sub_sub_self (by omega)]
  have he : D.coeff 0= -2*(D.coeff 2)^3-4*D.coeff 2*D.coeff 1 := by
    unfold line at hl
    linear_combination 2*hl-D.coeff 0*(zero13 (F:=F))
  have hb : B.coeff 7=(reflect 8 B).coeff 1 := by
    rw [coeff_reflect,revAt_le (by decide : 1≤8)]
  rw [transverse,h.skewM,project,project,low_rem h.rows.degJ,
    hj 3 (by decide),hj 4 (by decide),hj 6 (by decide),he,hb]
  exact (h.linear hl).skew

end Face
end MF01.LastGate.CrossLift
