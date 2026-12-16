import NLA.MF01.BiPoly
import NLA.MF01.Bridge

/-! A one-parameter elimination with integer polynomial witnesses. -/

open Polynomial

namespace MF01

variable {a b : ℕ} {P S B L E : ℝ[X]} {w u : ℝ}

lemma derivative32 (h : Rows P S B L E w)
    (ha : (X+1)^a ∣ P + C u) (hb : (X-1)^b ∣ P - C u)
    (hab : a+b = 32) (ha' : 0 < a) (hb' : 0 < b) :
    ∃ t : ℝ, derivative P = C 32 * ((X+1)^(a-1) * (X-1)^(b-1)) * (X+C t) := by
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
  have hdeg : q.natDegree = 1 := by
    have he := congrArg natDegree hq
    rw [natDegree_derivative, h.degreeP, natDegree_mul hm.ne_zero hnq, endpoint_factor_degree] at he
    omega
  have hl := congrArg leadingCoeff hq
  rw [leadingCoeff_derivative,h.monicP.leadingCoeff,h.degreeP,leadingCoeff_mul,
    hm.leadingCoeff, one_mul,one_mul] at hl
  norm_num at hl
  refine ⟨q.coeff 0 / 32,?_⟩
  have he : q = C (32:ℝ) * (X+C (q.coeff 0 / 32)) := by
    rw [mul_add,← map_mul,show (32:ℝ)*(q.coeff 0 / 32) = q.coeff 0 by ring,
      hl,← coeff_natDegree,hdeg]
    exact eq_X_add_C_of_natDegree_le_one hdeg.le
  conv => lhs; rw [hq,he]
  ring

lemma discrepancy32 (h : Rows P S B L E w) (A R : ℝ[X]) (d : ℝ) (hd : d ≠ 0)
    (hA : A.coeff 16 = d) (hR : (A^2+R).natDegree ≤ 15)
    (he : derivative (R+C (d^2)*P) = 0) :
    (A^2+R).natDegree ≤ 12 := by
  have hdeg := derivative_eq_zero.mp he
  have hlow : ((R+C (d^2)*P) + C (d^2)*(S^2-P)).natDegree ≤ 12 :=
    natDegree_add_le_of_degree_le (by omega) ((natDegree_C_mul_le _ _).trans h.boundG)
  have hf : ((A - C d*S)*(A + C d*S)).natDegree ≤ 15 := by
    rw [show (A - C d*S)*(A + C d*S) = (A^2+R) - ((R+C (d^2)*P) + C (d^2)*(S^2-P))
      by rw [map_pow]; ring]
    exact (natDegree_sub_le _ _).trans (max_le hR (by omega))
  have hcoeff : (A + C d*S).coeff 16 ≠ 0 := by
    rw [coeff_add,hA,coeff_C_mul,monic_coeff_at h.monicS h.degreeS,mul_one,← two_mul]
    exact mul_ne_zero (by norm_num) hd
  have high := le_natDegree_of_ne_zero hcoeff
  have hn := ne_zero_of_natDegree_gt (show 0 < (A + C d*S).natDegree by omega)
  have heq : A = C d*S := by
    by_contra hne
    rw [natDegree_mul (sub_ne_zero.mpr hne) hn] at hf
    omega
  rw [show A^2+R = (R+C (d^2)*P) + C (d^2)*(S^2-P) by rw [heq,map_pow]; ring]
  exact hlow

lemma ZPoly.poly_append_zero (l : List ℤ) : ZPoly.poly (l ++ [0]) = ZPoly.poly l := by
  induction l with
  | nil => simp [ZPoly.poly]
  | cons a xs ih => rw [List.cons_append,ZPoly.poly,ZPoly.poly,ih]

lemma BiPoly.exclude32 (A : T) (H G U V : List ℤ) (d k : ℤ)
    (hab : a+b = 32) (ha' : 0 < a) (hb' : 0 < b)
    (ok : valid a b A H G U V d k = true) : ¬ Candidate a b := by
  rintro ⟨P,S,B,L,E,w,u,h,hu,ha,hb⟩
  obtain ⟨t,ht⟩ := derivative32 h ha hb hab ha' hb'
  simp only [valid,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,hk⟩,hA⟩,hHG⟩,hH⟩,hG⟩,hW⟩,hBez⟩ := ok
  have hA' : (poly t A).coeff 16 = (d:ℝ) := by
    rw [poly_coeff,hA]
    simp [ZPoly.poly]
  have hH' := congrArg ZPoly.poly hH
  have hG' := congrArg ZPoly.poly hG
  have hp : ZPoly.poly [1,1] = X + 1 := by simp [ZPoly.poly, add_comm]
  have hn : ZPoly.poly [-1,1] = X - 1 := by simp [ZPoly.poly, sub_eq_add_neg,add_comm]
  rw [ZPoly.poly_diff,ZPoly.poly_scale,ZPoly.poly,Int.cast_zero,map_zero,zero_add,
    ZPoly.poly_mul,ZPoly.poly_pow,ZPoly.poly_pow,hp,hn] at hH'
  rw [ZPoly.poly_diff,ZPoly.poly_scale,ZPoly.poly_append_zero,
    ZPoly.poly_mul,ZPoly.poly_pow,ZPoly.poly_pow,hp,hn] at hG'
  let R := ZPoly.poly H + C t * ZPoly.poly G
  have hr : derivative (R+C ((d:ℝ)^2)*P) = 0 := by
    dsimp [R]
    rw [map_add,map_add,derivative_mul,derivative_C,derivative_mul,derivative_C,
      hH',hG',ht,show C (((-32*d*d : ℤ):ℝ)) = -(C (32:ℝ)*C ((d:ℝ)^2)) by
        rw [← map_mul,← map_neg]; congr 1; push_cast; ring]
    ring
  have hw : poly t (residual A H G) = (poly t A)^2+R := by
    rw [residual,poly_add,poly_mul,poly_pair _ _ _ hHG,sq]
  have hdeg := degree_drop t hW
  rw [hw] at hdeg
  have hlow := discrepancy32 h _ _ _ (by exact_mod_cast hd : (d:ℝ) ≠ 0) hA' hdeg hr
  rw [← hw] at hlow
  have hdelta := checkBezout_sound t hBez (by exact_mod_cast hk) hlow
  rw [ZPoly.poly_delta,ZPoly.poly_delta] at hdelta
  have hl : P.eval (-1) + u = 0 := by
    simpa using eval_eq_zero_of_dvd_of_eval_eq_zero ha
      (show (((X+1:ℝ[X])^a).eval (-1)) = 0 by simp [zero_pow ha'.ne'])
  have hh : P.eval 1 - u = 0 := by
    simpa using eval_eq_zero_of_dvd_of_eval_eq_zero hb
      (show (((X-1:ℝ[X])^b).eval 1) = 0 by simp [zero_pow hb'.ne'])
  have hc := eq_C_of_derivative_eq_zero hr
  have hv : (R+C ((d:ℝ)^2)*P).eval 1 = (R+C ((d:ℝ)^2)*P).eval (-1) := by
    rw [hc,eval_C,eval_C]
  simp only [R,eval_add,eval_mul,eval_C] at hv
  have hl' : P.eval (-1) = -u := eq_neg_of_add_eq_zero_left hl
  rw [hl',sub_eq_zero.mp hh] at hv
  have hne : (d:ℝ)^2 * u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hd)) hu
  apply hne
  linarith

end MF01
