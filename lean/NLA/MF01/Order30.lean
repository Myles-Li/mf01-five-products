import NLA.MF01.Data30
import NLA.MF01.Exact31

/-! From the original endpoint constraints to the cubic derivative factor.
    Each of the three unknown coefficients is an arbitrary real number. -/

open Polynomial

namespace MF01

variable {a b : ℕ} {P S B L E : ℝ[X]} {w y : ℝ}

lemma derivative30 (h : Rows P S B L E w)
    (ha : (X+1)^a ∣ P + C y) (hb : (X-1)^b ∣ P - C y)
    (hab : a+b = 30) (ha' : 0 < a) (hb' : 0 < b) :
    ∃ t u v : ℝ, derivative P = C 32 * ((X+1)^(a-1) * (X-1)^(b-1)) *
      (X^3+C t*X^2+C u*X+C v) := by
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
  have hdeg : q.natDegree = 3 := by
    have he := congrArg natDegree hq
    rw [natDegree_derivative,h.degreeP,natDegree_mul hm.ne_zero hnq,endpoint_factor_degree] at he
    omega
  have hl := congrArg leadingCoeff hq
  rw [leadingCoeff_derivative,h.monicP.leadingCoeff,h.degreeP,leadingCoeff_mul,
    hm.leadingCoeff,one_mul,one_mul] at hl
  norm_num at hl
  refine ⟨q.coeff 2/32,q.coeff 1/32,q.coeff 0/32,?_⟩
  have he : q = C (32:ℝ) * (X^3+C (q.coeff 2/32)*X^2+C (q.coeff 1/32)*X+C (q.coeff 0/32)) := by
    have h3 : q.coeff 3 = 32 := by rw [← hdeg,coeff_natDegree,hl]
    ext i
    rw [coeff_C_mul,coeff_add,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,
      coeff_C]
    by_cases hi : i ≤ 3
    · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> norm_num [h3] <;> ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega)]
      ring
  conv => lhs; rw [hq,he]
  ring

namespace ScalarRows.Data

noncomputable def interp (z : Data) (t u v : ℝ) : ℝ[X] :=
  ZPoly.poly z.H + C t*ZPoly.poly z.G + C u*ZPoly.poly z.K + C v*ZPoly.poly z.N

lemma init_derivative (z : Data) (hs : z.setup a b = true) {t u v : ℝ}
    (ht : derivative P = C 32 * ((X+1)^(a-1) * (X-1)^(b-1)) *
      (X^3+C t*X^2+C u*X+C v)) :
    derivative (z.interp t u v+C ((z.d:ℝ)^2)*P) = 0 := by
  simp only [setup,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨_,hH⟩,hG⟩,hK⟩,hN⟩ := hs
  have hH' := congrArg ZPoly.poly hH
  have hG' := congrArg ZPoly.poly hG
  have hK' := congrArg ZPoly.poly hK
  have hN' := congrArg ZPoly.poly hN
  have hp : ZPoly.poly [1,1] = X + 1 := by simp [ZPoly.poly, add_comm]
  have hn : ZPoly.poly [-1,1] = X - 1 := by simp [ZPoly.poly, sub_eq_add_neg,add_comm]
  rw [ZPoly.poly_diff,ZPoly.poly_scale,ZPoly.poly,ZPoly.poly,ZPoly.poly,Int.cast_zero,
    map_zero,zero_add,zero_add,zero_add,ZPoly.poly_mul,ZPoly.poly_pow,ZPoly.poly_pow,hp,hn] at hH'
  rw [ZPoly.poly_diff,ZPoly.poly_scale,ZPoly.poly,ZPoly.poly,Int.cast_zero,map_zero,zero_add,
    zero_add,ZPoly.poly_append_zero,ZPoly.poly_mul,ZPoly.poly_pow,ZPoly.poly_pow,hp,hn] at hG'
  rw [ZPoly.poly_diff,ZPoly.poly_scale,ZPoly.poly,Int.cast_zero,map_zero,zero_add,
    ZPoly.poly_append_zero,ZPoly.poly_append_zero,ZPoly.poly_mul,ZPoly.poly_pow,ZPoly.poly_pow,
    hp,hn] at hK'
  rw [ZPoly.poly_diff,ZPoly.poly_scale,ZPoly.poly_append_zero,ZPoly.poly_append_zero,
    ZPoly.poly_append_zero,ZPoly.poly_mul,ZPoly.poly_pow,ZPoly.poly_pow,hp,hn] at hN'
  dsimp [interp]
  rw [map_add,map_add,map_add,map_add,derivative_mul,derivative_C,derivative_mul,derivative_C,
    derivative_mul,derivative_C,derivative_mul,derivative_C,hH',hG',hK',hN',ht,
    show C (((-32*z.d*z.d : ℤ):ℝ)) = -(C (32:ℝ)*C ((z.d:ℝ)^2)) by
      rw [← map_mul,← map_neg]; congr 1; push_cast; ring]
  ring

variable (z : Data) (t u v : ℝ)

lemma value_lin (a b c d : ℤ) :
    value t u v (lin a b c d) = (a:ℝ)+t*b+u*c+v*d := by
  simp [value,lin,TriPoly.poly,BiPoly.poly,ZPoly.poly]

lemma val_W (i : ℕ) :
    val t u v (z.W i) = ((poly t u v z.A)^2 + z.interp t u v).coeff i := by
  rw [W,val_cons,value_c,R,value_lin,val_row,sq,interp]
  simp only [coeff_add,coeff_C_mul,ZPoly.poly_coeff,Int.cast_one,one_mul]
  ring

lemma val_J (i : ℕ) :
    val t u v (z.J i) = ((poly t u v z.D)^2 - C (z.d:ℝ)*poly t u v z.A).coeff i := by
  rw [J,val_cons,value_c,val_row,sq,coeff_sub,coeff_C_mul,poly_coeff t u v z.A]
  push_cast
  ring

lemma val_F (i : ℕ) :
    val t u v (z.F i) =
      ((poly t u v z.A)^2 + z.interp t u v + poly t u v z.D*poly t u v z.Y).coeff i := by
  rw [F,val_append,val_W,val_row]
  simp only [coeff_add]

end ScalarRows.Data
end MF01
