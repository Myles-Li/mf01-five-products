import NLA.MF01.Translation
import NLA.MF01.Normalize19

/-! Move the high-order endpoint to zero and the other endpoint to -1.
No use of a residue characteristic in the change of variables. -/
open Polynomial
namespace MF01.Hermite7

variable {P S B L E : ℝ[X]} {t : ℝ}

private lemma move_factor {A : ℝ[X]} {n : ℕ} (hn : n ≤ 32)
    (hd : A.natDegree = n) (hp : P.natDegree = 32) (h : A ∣ P) :
    dil (2:ℝ)⁻¹ n (taylor 1 A) ∣ dil (2:ℝ)⁻¹ 32 (taylor 1 P) := by
  obtain ⟨Q,hQ⟩ := h
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  rw [hQ] at hp hP ⊢
  have ha : A ≠ 0 := left_ne_zero_of_mul hP
  have hq : Q ≠ 0 := right_ne_zero_of_mul hP
  rw [natDegree_mul ha hq,hd] at hp
  refine ⟨dil (2:ℝ)⁻¹ (32-n) (taylor 1 Q),?_⟩
  rw [taylor_mul,← dil_mul _ (show (taylor 1 A).natDegree ≤ n by rw [natDegree_taylor,hd])
    (show (taylor 1 Q).natDegree ≤ 32-n by rw [natDegree_taylor];omega),
    Nat.add_sub_of_le hn]

lemma move {a b : ℕ} (ha : a ≤ 32) (hb : b ≤ 32) (h : Candidate a b) :
    ∃ (P S B L E : ℝ[X]) (t : ℝ), Six P S B L E ∧ t ≠ 0 ∧
      (X+1)^a ∣ P+C t ∧ X^b ∣ P-C t := by
  obtain ⟨P,S,B,L,E,w,t,hR,ht,h1,h2⟩ := h
  have hm := (hR.six.translate 1).dilate (2:ℝ)⁻¹
  have hd : (taylor 1 P).natDegree ≤ 32 := by rw [natDegree_taylor,hR.degreeP]
  have hC : (C t).natDegree ≤ 32 := by simp
  have hl : (X+1:ℝ[X]).natDegree = 1 := natDegree_X_add_C 1
  have hr : (X-1:ℝ[X]).natDegree = 1 := natDegree_X_sub_C 1
  have hL := move_factor ha (by rw [natDegree_pow,hl,mul_one])
    (by rw [natDegree_add_C,hR.degreeP]) h1
  have hH := move_factor hb (by rw [natDegree_pow,hr,mul_one])
    (by rw [natDegree_sub_C,hR.degreeP]) h2
  have hX : taylor 1 (X+1:ℝ[X]) = X+C 2 := by
    rw [map_add,taylor_X,taylor_one,map_one,map_ofNat];ring
  have hY : taylor 1 (X-1:ℝ[X]) = X := by
    rw [map_sub,taylor_X,taylor_one,add_sub_cancel_right]
  have hx : dil (2:ℝ)⁻¹ 1 (X+C 2) = X+1 := by
    rw [dil_add _ natDegree_X_le (by simp),dil_X,dil_C];norm_num
  have hpow := dil_pow (2:ℝ)⁻¹ (natDegree_X_add_C (2:ℝ)).le a
  have hpow' := dil_pow (2:ℝ)⁻¹ (natDegree_X_le (R:=ℝ)) b
  rw [mul_one,hx] at hpow
  rw [mul_one,dil_X] at hpow'
  rw [taylor_pow,hX,hpow,map_add,taylor_C,dil_add _ hd hC,dil_C] at hL
  rw [taylor_pow,hY,hpow',map_sub,taylor_C,dil_sub _ hd hC,dil_C] at hH
  exact ⟨_,_,_,_,_,_,hm,mul_ne_zero ht (by positivity),hL,hH⟩

/-- Integral normalization with value 2 at -1; the leading coefficient is 1 modulo 7. -/
noncomputable def H {R : Type*} [CommRing R] (z : R) : R[X] :=
  C (-1776060 * z^0) * X^28 +
  C (-12892880 * z^1) * X^27 +
  C (-40166280 * z^2) * X^26 +
  C (-69621552 * z^3) * X^25 +
  C (-72522450 * z^4) * X^24 +
  C (-45405360 * z^5) * X^23 +
  C (-15823080 * z^6) * X^22 +
  C (-2368080 * z^7) * X^21

lemma H_map {R F : Type*} [CommRing R] [CommRing F] (π : R →+* F) (z : R) :
    (H z).map π = H (π z) := by
  simp only [H,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  simp only [map_mul,map_neg,map_pow,map_ofNat]

lemma H_deg {R : Type*} [CommRing R] (z : R) : (H z).natDegree ≤ 28 := by
  dsimp [H]; compute_degree!

lemma H_factors : (X+1)^8 ∣ H (1:ℝ) - C 2 ∧ X^21 ∣ H (1:ℝ) := by
  constructor
  · refine ⟨ZPoly.poly [-2,16,-72,240,-660,1584,-3432,6864,-12870,22880,-38896,63648,-100776,155040,-232560,341088,-490314,692208,-961400,1315600,-1776060],?_⟩
    norm_num [H,ZPoly.poly,map_ofNat]
    ring
  · rw [X_pow_dvd_iff]
    intro i hi
    simp only [H,coeff_add,coeff_C_mul_X_pow,if_neg (show i ≠ 28 by omega),
      if_neg (show i ≠ 27 by omega),if_neg (show i ≠ 26 by omega),
      if_neg (show i ≠ 25 by omega),if_neg (show i ≠ 24 by omega),
      if_neg (show i ≠ 23 by omega),if_neg (show i ≠ 22 by omega),
      if_neg (show i ≠ 21 by omega),add_zero]

theorem decomposition (h : Candidate 8 21) :
    ∃ (D S B L E : ℝ[X]) (g : ℝ), D.Monic ∧ D.natDegree = 3 ∧ g ≠ 0 ∧
      Six (X^21*D*(X+1)^8+C g*H 1) S B L E := by
  obtain ⟨P,S,B,L,E,t,hp,ht,h1,h2⟩ := move (by decide : 8 ≤ 32) (by decide : 21 ≤ 32) h
  have hm := monic_of_natDegree_le_of_coeff_eq_one 32 hp.degP hp.topP
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hp.degP (by rw [hp.topP];exact one_ne_zero)
  have hc : IsCoprime (X:ℝ[X]) (X+1) := ⟨-1,1,by ring⟩
  have hdiv : X^21*(X+1)^8 ∣ P-C t-C (-t)*H 1 := by
    apply hc.pow.mul_dvd
    · exact h2.sub (H_factors.2.mul_left _)
    · convert h1.sub (H_factors.1.mul_left (C (-t))) using 1
      rw [map_neg,map_ofNat];ring
  obtain ⟨D,hD⟩ := hdiv
  have hh : (C (-t)*H 1).natDegree < (P-C t).natDegree :=
    (natDegree_C_mul_le _ _).trans_lt ((H_deg _).trans_lt (by rw [natDegree_sub_C,hd];decide))
  have hy : (X+1:ℝ[X]).Monic := monic_X_add_C 1
  have hxy := (monic_X_pow (R:=ℝ) 21).mul (hy.pow 8)
  have hmd : D.Monic := by
    have hv := congrArg leadingCoeff hD
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hh),
      leadingCoeff_sub_of_degree_lt (degree_lt_degree (by rw [natDegree_C,hd];decide)),
      hm.leadingCoeff,leadingCoeff_mul,hxy.leadingCoeff,one_mul] at hv
    exact hv.symm
  have hd' := congrArg natDegree hD
  rw [natDegree_sub_eq_left_of_natDegree_lt hh,natDegree_sub_C,hd,hxy.natDegree_mul hmd,
    (monic_X_pow 21).natDegree_mul (hy.pow 8),natDegree_X_pow,natDegree_pow,
    show (X+1:ℝ[X]).natDegree=1 from natDegree_X_add_C 1] at hd'
  refine ⟨D,S,B,L,E-C (-t),-t,hmd,by omega,neg_ne_zero.mpr ht,?_⟩
  rw [mul_right_comm (X^21) D,← hD,sub_add_cancel,sub_eq_add_neg,← map_neg]
  exact hp.shift (-t)

end MF01.Hermite7
