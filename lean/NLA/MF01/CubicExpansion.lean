import NLA.MF01.CubicData
import NLA.MF01.OrdinaryExclude

open Polynomial
namespace MF01.Cubic19

open Truncated19

variable {R F : Type*} [CommRing R] [Field F]
  {u v w s g d t0 t1 t2 t3 t4 t5 t6 t7 t8 : R} {A : R[X]}

lemma b7_map {T : Type*} [CommRing T] (π : R →+* T) (u v w : R) :
    π (b7 u v w) = b7 (π u) (π v) (π w) := by simp [b7,map_ofNat]

lemma b8_map {T : Type*} [CommRing T] (π : R →+* T) (u v w : R) :
    π (b8 u v w) = b8 (π u) (π v) (π w) := by simp [b8,map_ofNat]

lemma b9_map {T : Type*} [CommRing T] (π : R →+* T) (u v w : R) :
    π (b9 u v w) = b9 (π u) (π v) (π w) := by simp [b9,map_ofNat]

lemma b10_map {T : Type*} [CommRing T] (π : R →+* T) (u v w : R) :
    π (b10 u v w) = b10 (π u) (π v) (π w) := by simp [b10,map_ofNat]

lemma b11_map {T : Type*} [CommRing T] (π : R →+* T) (u v w : R) :
    π (b11 u v w) = b11 (π u) (π v) (π w) := by simp [b11,map_ofNat]

lemma b12_map {T : Type*} [CommRing T] (π : R →+* T) (u v w : R) :
    π (b12 u v w) = b12 (π u) (π v) (π w) := by simp [b12,map_ofNat]

noncomputable def left (u v w : R) := hroot X (C u) (C v) (C w)
noncomputable def factor (u v w : R) := cubic X (C u) (C v) (C w)
noncomputable def approxS (u v w s : R) :=
  left u v w * rightRoot (X-1) (2*C s)
noncomputable def specialP (A : R[X]) (u v w s g : R) :=
  X^9*(X-1)^19*factor u v w*((X-1)+8*C s)+C g*A

lemma left_top (u v w : R) :
    (left u v w).natDegree ≤ 6 ∧ (left u v w).coeff 6 = 1 := by
  have he : left u v w = X^6 + C (h1 u v w)*X^5 + C (h2 u v w)*X^4 +
      C (h3 u v w)*X^3 + C (h4 u v w)*X^2 + C (h5 u v w)*X + C (h6 u v w) := by
    simp [left,hroot,h1,h2,h3,h4,h5,h6,map_ofNat]
  rw [he]
  exact ⟨by compute_degree!,by norm_num [coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_X_pow]⟩

lemma approxS_top (u v w s : R) :
    (approxS u v w s).natDegree ≤ 16 ∧ (approxS u v w s).coeff 16 = 1 := by
  obtain ⟨hl,hl'⟩ := left_top u v w
  obtain ⟨hr,hr'⟩ := right_top (2*s)
  rw [map_mul,map_ofNat] at hr hr'
  refine ⟨natDegree_mul_le_of_le hl hr,?_⟩
  rw [approxS,show (16:ℕ)=6+10 from rfl,coeff_mul_add_eq_of_natDegree_le hl hr,hl',hr',one_mul]

lemma approxS_map (π : R →+* F) (hu : π u=0) (hv : π v=0) (hw : π w=0) (hs : π s=0) :
    (approxS u v w s).map π = X^6*(X-1)^10 := by
  simp [approxS,left,hroot,h1,h2,h3,h4,h5,h6,rightRoot,hu,hv,hw,hs]

noncomputable def leftErr (t0 t1 t2 t6 t7 t8 : R) :=
  C t0*X^5+C t1*X^4+C t2*X^3+C t6*X^2+C t7*X+C t8

lemma left_sq_divided (h0 : b7 u v w=d*t0) (h1' : b8 u v w=d*t1)
    (h2' : b9 u v w=d*t2) (h6' : b10 u v w=d*t6) (h7 : b11 u v w=d*t7)
    (h8 : b12 u v w=d*t8) :
    (left u v w)^2-X^9*factor u v w = C d * leftErr t0 t1 t2 t6 t7 t8 := by
  rw [left,factor,hsq,← b7_map C,← b8_map C,← b9_map C,← b10_map C,← b11_map C,← b12_map C,h0,h1',h2',h6',h7,h8,leftErr]
  simp only [map_mul]
  ring

noncomputable def err (A : R[X]) (u v w s t0 t1 t2 t3 t4 t5 t6 t7 t8 : R) :=
  leftErr t0 t1 t2 t6 t7 t8 * (rightRoot (X-1) (2*C s))^2 +
  X^9 * factor u v w * (C t4 * 2^11 * rightLow (X-1) (2*C s) +
    C t5 * 2^19 * rightHigh (X-1) (2*C s)) - C t3*A

lemma err_eq (h0 : b7 u v w=d*t0) (h1' : b8 u v w=d*t1)
    (h2' : b9 u v w=d*t2) (h3' : g=d*t3) (h4' : 19*s^11=d*t4)
    (h5' : s^19=d*t5) (h6' : b10 u v w=d*t6) (h7 : b11 u v w=d*t7)
    (h8 : b12 u v w=d*t8) :
    (approxS u v w s)^2-specialP A u v w s g = C d * err A u v w s t0 t1 t2 t3 t4 t5 t6 t7 t8 := by
  have hl := left_sq_divided h0 h1' h2' h6' h7 h8
  have hr := right_sq (X-1) (2*C s)
  have ha : (19:R[X])*(2*C s)^11=C d*C t4*2^11 := by
    rw [← map_mul C,← h4',map_mul,map_pow,map_ofNat];ring
  have hb : (2*C s)^19=C d*C t5*2^19 := by
    rw [← map_mul C,← h5',map_pow];ring
  rw [ha,hb] at hr
  rw [approxS,specialP,err,mul_pow,sub_eq_iff_eq_add.mp hl,h3',map_mul C d t3]
  let x := (rightRoot (X-1) (2*C s))^2
  have hq : X^9*factor u v w*x =
      X^9*factor u v w*
       (C d*C t4*2^11*rightLow (X-1) (2*C s)+C d*C t5*2^19*rightHigh (X-1) (2*C s)+
        (X-1)^19*((X-1)+4*(2*C s))) := by
    rw [← sub_eq_iff_eq_add.mp hr]
  linear_combination hq

lemma err_map (π : R →+* F) (hu : π u=0) (hv : π v=0) (hw : π w=0) (hs : π s=0)
    (hA : A.map π = X^19) (h6' : π t6=0) (h7 : π t7=0) (h8 : π t8=0) :
    (err A u v w s t0 t1 t2 t3 t4 t5 t6 t7 t8).map π =
      C (π t0)*(X^5*(X-1)^20) + C (π t1)*(X^4*(X-1)^20) + C (π t2)*(X^3*(X-1)^20) +
      C (-(π t3))*X^19 + C (π t4*2^11*(-3536))*(X^12*(X-1)^9) +
      C (π t5*2^19*(-55621280))*(X^12*(X-1)) := by
  simp [err,leftErr,factor,cubic,rightRoot,rightLow,rightHigh,hu,hv,hw,hs,hA,h6',h7,h8,map_ofNat]
  ring

end MF01.Cubic19
