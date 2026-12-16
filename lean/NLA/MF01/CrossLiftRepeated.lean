import NLA.MF01.CrossLiftProject

/-! On the discriminant component B=(X+u)(X+v)^7 is exact, so the
    skew projection is twice v^13. This includes triple roots. -/
open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] [CharP F 13] {z : F} {D S B L E : F[X]}

namespace Face
variable (h : Face z D S B L E)
include h

lemma j_repeated {u v : F} (hd : D=(X+C u)^2*(X+C v)) :
    B^2-S=C (v^13)*D := by
  let T := (X+C u)*(X+C v)^7
  have hm : T.Monic := (monic_X_add_C u).mul ((monic_X_add_C v).pow 7)
  have ht : T.natDegree=8 := by
    rw [show T=_ from rfl,(monic_X_add_C u).natDegree_mul ((monic_X_add_C v).pow 7),
      natDegree_X_add_C,natDegree_pow,natDegree_X_add_C]
  have he : T^2-S=C (v^13)*D := by
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    rw [show T=_ from rfl,mul_pow,← pow_mul,show 7*2=13+1 by decide,
      pow_succ (X+C v) 13,add_pow_char _ _ 13,← map_pow,h.sq_root,hd]
    ring
  have h0 := hm.coeff_natDegree
  rw [ht] at h0
  have hs : (B+T).natDegree=8 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_add_le_of_degree_le h.rows.degB ht.le)
      (by rw [coeff_add,h.rows.topB,h0,one_add_one_eq_two];exact two_unit13)
  have hw : (B^2-T^2).natDegree≤6 := by
    rw [show B^2-T^2=(B^2-S)-C (v^13)*D by linear_combination -he]
    exact (natDegree_sub_le _ _).trans (max_le h.rows.degJ
      ((natDegree_C_mul_le _ _).trans (h.degree.le.trans (by decide))))
  have hb : B=T := by
    by_contra hn
    rw [sq_sub_sq,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<(B+T).natDegree))
      (sub_ne_zero.mpr hn)] at hw
    omega
  rw [hb,he]

lemma transverse_repeated {u v : F} (hd : D=(X+C u)^2*(X+C v)) :
    transverse D S B=2*v^13 := by
  have ht := h.monic.coeff_natDegree
  rw [h.degree] at ht
  rw [transverse,project,project,low_rem h.rows.degJ,h.j_repeated hd,coeff_C_mul,
    coeff_C_mul,coeff_C_mul,ht,
    coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by decide : 3<4)),
    coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by decide : 3<6))]
  ring

lemma transverse_nonzero (hc : D.coeff 0≠0) : transverse D S B≠0 := by
  rcases h.factors with hl|hd
  · have ha : D.coeff 2≠0 := by
      intro hz
      have he : D.coeff 0=0 := by
        unfold line at hl
        rw [hz] at hl
        linear_combination 2*hl-D.coeff 0*(zero13 (F:=F))
      exact hc he
    have h5 : (5:F)≠0 := by
      exact_mod_cast (show ((5:ℕ):F)≠0 from fun hz =>
        (by decide : ¬13∣5) ((CharP.cast_eq_zero_iff F 13 _).mp hz))
    rw [h.transverse_line hl]
    exact mul_ne_zero h5 (pow_ne_zero _ ha)
  obtain ⟨u,v,he,hv⟩ := repeated_shape h.monic h.degree hd
  rw [h.transverse_repeated he]
  exact mul_ne_zero two_unit13 (pow_ne_zero _ (right_ne_zero_of_mul (hv ▸ hc : u^2*v≠0)))

end Face
end MF01.LastGate.CrossLift
