import NLA.MF01.CrossLiftStaticProof

open Polynomial
namespace MF01.LastGate.CrossLift.Cert
open Digits13 Digits13.Form
variable {F R : Type*} [Field F] [CharP F 13] [CommRing R] {ρ : R →+* F}
    {z g f : R} {H A M B : R[X]} {r : F}

omit [CharP F 13] in
lemma gate_zero {q : F} (h : Simple.Points r q) : ev r 0 0 Simple.gate=0 := by
  have he := h.equation
  rw [Simple.gate,table,ev_row_zero] at he
  exact he

omit [CharP F 13] in
lemma normalized_y {q : F} (h : Simple.Points r q) : q=y r := by
  have he := h.shape
  rw [Simple.curve,table,ev_row_zero] at he
  exact he

lemma good (hc : -2-4*r≠0) : Good (model r) := by
  have hd : interp r d=X^3+X^2+C r*X+C (-2-4*r) := (Simple.cubic_match r 0).symm
  constructor
  · change (interp r d).coeff 0≠0
    rw [hd];simpa
  change (interp r b).natDegree=8
  apply natDegree_eq_of_le_of_coeff_ne_zero (degree _ _ _ (by decide))
  rw [interp_coeff]
  change ev r 0 0 (row [1])≠0
  simp [row,ev]

lemma get_m (r : F) : interp r d^2=interp r m := stk_pow r 0 Simple.square

lemma matches_initial (h : Point ρ z g f H A M B)
    (hx : ρ (H.coeff 1)=r) : initial ρ z f H A M B=model r := by
  have ht := h.tests
  have hc := h.line
  have he := h.ratio
  rw [hx] at ht hc he
  have hy := normalized_y ht
  have hr := gate_zero ht
  have hs := h.toThickRows.map ρ
  rw [h.bar] at hs
  have hD : H.map ρ=interp r d := by
    have hh : H.map ρ=X^3+X^2+C r*X+C (-2-4*r) := by
      have hd : (H.map ρ).natDegree=3 :=
        natDegree_eq_of_le_of_coeff_ne_zero hs.degH (hs.topH.trans_ne one_ne_zero)
      rw [cubic_eq (monic_of_natDegree_le_of_coeff_eq_one _ hs.degH hs.topH) hd,
        coeff_map,coeff_map,coeff_map,h.norm,map_one,map_one,one_mul,hx,hc]
    exact hh.trans (Simple.cubic_match r 0)
  have hm : M.map ρ=interp r m := by
    rw [← get_m,← hD]
    ext i
    simp only [hs.high,mul_zero,zero_mul,add_zero]
  have hb : B.map ρ=interp r b := by
    have hi : (interp r b).coeff 8=1 := by
      rw [interp_coeff]
      change ev r 0 0 (row [1])=1
      simp [row,ev]
    apply octic_unique hs.degB hs.topB (degree r b 8 (by decide)) hi hs.root
    intro i h'
    have hh : interp r b^2=X^13*interp r d+poly r 0 Simple.low := Simple.octic_match r 0
    rw [hh,hD,map_zero,zero_mul,add_zero,coeff_add,coeff_eq_zero_of_natDegree_lt
      ((Simple.poly_deg r 0 Simple.low 6 (by decide)).trans_lt h'),add_zero]
  have ha : A.map ρ=interp r a := by
    apply inverse_unique (H:=H.map ρ)
      (by rw [coeff_map];exact (h.hc.map ρ).ne_zero) hs.degA (degree r a 12 (by decide))
    intro i hi
    apply mul_left_cancel₀ two_unit13
    rw [hs.mid i hi,zero_mul,add_zero,map_one,hD,← coeff_C_mul,← mul_assoc,get_a hr,
      coeff_add,coeff_X_pow_mul',if_neg (by omega),add_zero]
  have hf : ρ f=value r fac := by
    rw [show (ρ z)^14=((ρ z)^2)^7 by ring,hy,hc,get_f hr] at he
    have hn : 4*(-2-4*r)^13≠0 := mul_ne_zero
      (by rw [show (4:F)=2^2 by norm_num];exact pow_ne_zero 2 two_unit13)
      (pow_ne_zero 13 (hc ▸ (h.hc.map ρ).ne_zero))
    have hn' : y r≠0 := hy ▸ pow_ne_zero 2 (h.unit.map ρ).ne_zero
    rw [hy] at ht
    exact (mul_left_cancel₀ hn (mul_right_cancel₀ (pow_ne_zero 7 hn')
      (mul_right_cancel₀ ht.second he))).symm
  rw [initial,hy,hf,hD,ha,hm,hb]
  rfl

end MF01.LastGate.CrossLift.Cert
