import NLA.MF01.TriPoly
import NLA.MF01.Exact32

/-! Soundness for two free derivative coefficients. In addition to three
    square-root rows this uses the first fourth-root row. -/

open Polynomial

namespace MF01

variable {a b : ℕ} {P S B L E : ℝ[X]} {w v : ℝ}

lemma derivative31 (h : Rows P S B L E w)
    (ha : (X+1)^a ∣ P + C v) (hb : (X-1)^b ∣ P - C v)
    (hab : a+b = 31) (ha' : 0 < a) (hb' : 0 < b) :
    ∃ t u : ℝ, derivative P = C 32 * ((X+1)^(a-1) * (X-1)^(b-1)) *
      (X^2 + C t*X + C u) := by
  have hdvd : (X+1)^(a-1) * (X-1)^(b-1) ∣ derivative P := by
    apply endpoint_coprime.pow.mul_dvd
    · simpa using pow_sub_one_dvd_derivative_of_pow_dvd ha
    · simpa using pow_sub_one_dvd_derivative_of_pow_dvd hb
  have hm : ((X+1:ℝ[X])^(a-1) * (X-1)^(b-1)).Monic := by
    simpa using ((monic_X_add_C (1:ℝ)).pow (a-1)).mul ((monic_X_sub_C 1).pow (b-1))
  obtain ⟨q,hq⟩ := hdvd
  have hne : derivative P ≠ 0 := derivative_ne_zero.mpr (by rw [h.degreeP]; decide)
  have hnq : q ≠ 0 := by
    intro he
    rw [he,mul_zero] at hq
    exact hne hq
  have hdeg : q.natDegree = 2 := by
    have he := congrArg natDegree hq
    rw [natDegree_derivative,h.degreeP,natDegree_mul hm.ne_zero hnq,endpoint_factor_degree] at he
    omega
  have hl := congrArg leadingCoeff hq
  rw [leadingCoeff_derivative,h.monicP.leadingCoeff,h.degreeP,leadingCoeff_mul,
    hm.leadingCoeff,one_mul,one_mul] at hl
  norm_num at hl
  let r := q - C 32*X^2
  have hr : r.natDegree ≤ 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    dsimp [r]
    rw [coeff_sub,coeff_C_mul_X_pow]
    by_cases he : n = 2
    · subst n
      rw [if_pos rfl,← hdeg,coeff_natDegree,hl,sub_self]
    · rw [if_neg he,coeff_eq_zero_of_natDegree_lt (by omega),sub_zero]
  refine ⟨r.coeff 1 / 32,r.coeff 0 / 32,?_⟩
  have he : q = C (32:ℝ) * (X^2+C (r.coeff 1 / 32)*X+C (r.coeff 0 / 32)) := by
    rw [mul_add,mul_add,← mul_assoc _ _ X,← map_mul,← map_mul,
      show (32:ℝ)*(r.coeff 1 / 32) = r.coeff 1 by ring,
      show (32:ℝ)*(r.coeff 0 / 32) = r.coeff 0 by ring,
      add_assoc,← eq_X_add_C_of_natDegree_le_one hr]
    dsimp [r]
    ring
  conv => lhs; rw [hq,he]
  ring

lemma match_scaled_root {n : ℕ} (A R : ℝ[X]) (d : ℝ) (hd : d ≠ 0)
    (hm : S.Monic) (hdeg : S.natDegree = n) (hA : A.coeff n = d)
    (hR : (A^2+R).natDegree < n) (hS : ((C d*S)^2 + R).natDegree < n) :
    A = C d * S := by
  have hf : ((A-C d*S)*(A+C d*S)).natDegree < n := by
    rw [show (A-C d*S)*(A+C d*S) = (A^2+R) - ((C d*S)^2+R) by ring]
    exact (natDegree_sub_le _ _).trans_lt (max_lt hR hS)
  have hcoeff : (A+C d*S).coeff n ≠ 0 := by
    rw [coeff_add,hA,coeff_C_mul,monic_coeff_at hm hdeg,mul_one,← two_mul]
    exact mul_ne_zero (by norm_num) hd
  have high := le_natDegree_of_ne_zero hcoeff
  have hn := ne_zero_of_natDegree_gt (show 0 < (A+C d*S).natDegree by omega)
  by_contra hne
  rw [natDegree_mul (sub_ne_zero.mpr hne) hn] at hf
  omega

lemma lower31 (h : Rows P S B L E w) (A D R : ℝ[X]) {d : ℝ} (hd : d ≠ 0)
    (hA : A.coeff 16 = d) (hD : D.coeff 8 = d)
    (hW : (A^2+R).natDegree ≤ 15) (hJ : (D^2-C d*A).natDegree ≤ 7)
    (he : derivative (R+C (d^2)*P) = 0) :
    (A^2+R).natDegree ≤ 12 ∧ (D^2-C d*A).natDegree ≤ 6 := by
  have hdeg := derivative_eq_zero.mp he
  have hlow : ((C d*S)^2+R).natDegree ≤ 12 := by
    rw [show (C d*S)^2+R = (R+C (d^2)*P) + C (d^2)*(S^2-P) by rw [map_pow]; ring]
    exact natDegree_add_le_of_degree_le (by omega) ((natDegree_C_mul_le _ _).trans h.boundG)
  have hmatch := match_scaled_root A R d hd h.monicS h.degreeS hA (by omega) (by omega)
  have hlow' : ((C d*B)^2-C d*A).natDegree ≤ 6 := by
    rw [hmatch,show (C d*B)^2-C d*(C d*S) = C (d^2)*(B^2-S) by rw [map_pow]; ring]
    exact (natDegree_C_mul_le _ _).trans h.boundJ
  have hmatch' := match_scaled_root D (-(C d*A)) d hd h.monicB h.degreeB hD
    (by rw [← sub_eq_add_neg]; omega) (by rw [← sub_eq_add_neg]; omega)
  exact ⟨by rw [hmatch]; exact hlow,by rw [hmatch']; exact hlow'⟩

lemma TriPoly.exclude31 (A D : T) (H G K : List ℤ) (U V Y Z : BiPoly.T) (d k : ℤ)
    (hab : a+b = 31) (ha' : 0 < a) (hb' : 0 < b)
    (ok : valid a b A D H G K U V Y Z d k = true) : ¬ Candidate a b := by
  rintro ⟨P,S,B,L,E,w,v,h,hv,ha,hb⟩
  obtain ⟨t,u,ht⟩ := derivative31 h ha hb hab ha' hb'
  simp only [valid,setup,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hs,hk⟩,hW⟩,hJ⟩,hBez⟩ := ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,hA⟩,hD⟩,hHG⟩,hHK⟩,hH⟩,hG⟩,hK⟩ := hs
  have hA' : (poly t u A).coeff 16 = (d:ℝ) := by
    rw [poly_coeff,hA]
    simp [BiPoly.poly,ZPoly.poly]
  have hD' : (poly t u D).coeff 8 = (d:ℝ) := by
    rw [poly_coeff,hD]
    simp [BiPoly.poly,ZPoly.poly]
  have hH' := congrArg ZPoly.poly hH
  have hG' := congrArg ZPoly.poly hG
  have hK' := congrArg ZPoly.poly hK
  have hp : ZPoly.poly [1,1] = X + 1 := by simp [ZPoly.poly, add_comm]
  have hn : ZPoly.poly [-1,1] = X - 1 := by simp [ZPoly.poly, sub_eq_add_neg,add_comm]
  rw [ZPoly.poly_diff,ZPoly.poly_scale,ZPoly.poly,ZPoly.poly,Int.cast_zero,map_zero,
    zero_add,zero_add,ZPoly.poly_mul,ZPoly.poly_pow,ZPoly.poly_pow,hp,hn] at hH'
  rw [ZPoly.poly_diff,ZPoly.poly_scale,ZPoly.poly,Int.cast_zero,map_zero,zero_add,
    ZPoly.poly_append_zero,ZPoly.poly_mul,ZPoly.poly_pow,ZPoly.poly_pow,hp,hn] at hG'
  rw [ZPoly.poly_diff,ZPoly.poly_scale,ZPoly.poly_append_zero,ZPoly.poly_append_zero,
    ZPoly.poly_mul,ZPoly.poly_pow,ZPoly.poly_pow,hp,hn] at hK'
  let R := ZPoly.poly H + C t * ZPoly.poly G + C u * ZPoly.poly K
  have hr : derivative (R+C ((d:ℝ)^2)*P) = 0 := by
    dsimp [R]
    rw [map_add,map_add,map_add,derivative_mul,derivative_C,derivative_mul,derivative_C,
      derivative_mul,derivative_C,hH',hG',hK',ht,
      show C (((-32*d*d : ℤ):ℝ)) = -(C (32:ℝ)*C ((d:ℝ)^2)) by
        rw [← map_mul,← map_neg]; congr 1; push_cast; ring]
    ring
  have hw : poly t u (residual A H G K) = (poly t u A)^2+R := by
    rw [residual,poly_add,poly_mul,poly_triple _ _ _ _ _ hHG hHK,sq]
  have hj : poly t u (fourth A D d) = (poly t u D)^2-C (d:ℝ)*poly t u A := by
    rw [fourth,poly_add,poly_mul,poly_scale,sq]
    simp [BiPoly.poly,ZPoly.poly, sub_eq_add_neg]
  have hdeg := degree_drop t u (d:=15) hW
  have hdeg' := degree_drop t u (d:=7) hJ
  rw [hw] at hdeg
  rw [hj] at hdeg'
  obtain ⟨hlow,hlow'⟩ := lower31 h _ _ _ (by exact_mod_cast hd : (d:ℝ) ≠ 0)
    hA' hD' hdeg hdeg' hr
  rw [← hw] at hlow
  rw [← hj] at hlow'
  have hdelta := bezout_sound t u hBez (by exact_mod_cast hk) hlow hlow'
  rw [ZPoly.poly_delta,ZPoly.poly_delta,ZPoly.poly_delta] at hdelta
  have hl : P.eval (-1) + v = 0 := by
    simpa using eval_eq_zero_of_dvd_of_eval_eq_zero ha
      (show (((X+1:ℝ[X])^a).eval (-1)) = 0 by simp [zero_pow ha'.ne'])
  have hh : P.eval 1 - v = 0 := by
    simpa using eval_eq_zero_of_dvd_of_eval_eq_zero hb
      (show (((X-1:ℝ[X])^b).eval 1) = 0 by simp [zero_pow hb'.ne'])
  have hc := eq_C_of_derivative_eq_zero hr
  have hv' : (R+C ((d:ℝ)^2)*P).eval 1 = (R+C ((d:ℝ)^2)*P).eval (-1) := by
    rw [hc,eval_C,eval_C]
  simp only [R,eval_add,eval_mul,eval_C] at hv'
  have hl' : P.eval (-1) = -v := eq_neg_of_add_eq_zero_left hl
  rw [hl',sub_eq_zero.mp hh] at hv'
  have hne : (d:ℝ)^2 * v ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hd)) hv
  apply hne
  linarith

end MF01
