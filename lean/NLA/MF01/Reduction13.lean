import NLA.MF01.Bridge
import NLA.MF01.IntPoly

/-! Initial characteristic-zero reduction for the 169-point branch. No
    extra order of contact is assumed at either endpoint. -/

open Polynomial

namespace MF01

namespace Hermite13

def coeffs : List ℤ :=
  [0,16900975,0,-67603900,0,223092870,0,-531173500,0,929553625,0,-1216870200,
    0,1201269300,0,-892371480,0,492116625,0,-195695500,0,53117350,0,-8817900,0,676039]

def leftQ : List ℤ :=
  [4194304,-37624977,161968989,-438023495,822540355,-1123440682,1139393346,
    -861710382,481079430,-192965045,52701649,-8788507,676039]

def rightQ : List ℤ :=
  [4194304,37624977,161968989,438023495,822540355,1123440682,1139393346,
    861710382,481079430,192965045,52701649,8788507,676039]

noncomputable def H : ℝ[X] := C (1300075:ℝ)⁻¹ * ZPoly.poly coeffs

lemma derivative_H : derivative H = C 13 * (X^2 - 1)^12 := by
  have he : ZPoly.diff coeffs = ZPoly.scale (13*1300075) (ZPoly.pow [-1,0,1] 12) :=
    by decide +kernel
  have h := congrArg ZPoly.poly he
  have hp : ZPoly.poly [-1,0,1] = X^2-1 := by simp [ZPoly.poly]; ring
  rw [ZPoly.poly_diff,ZPoly.poly_scale,ZPoly.poly_pow,hp] at h
  rw [H,derivative_mul,derivative_C,zero_mul,zero_add,h,← mul_assoc,← map_mul]
  norm_num

lemma H_zero : H.eval 0 = 0 := by
  rw [H,eval_mul,← coeff_zero_eq_eval_zero (ZPoly.poly coeffs),ZPoly.poly_coeff]
  have he : coeffs.getD 0 0 = 0 := rfl
  rw [he,Int.cast_zero,mul_zero]

lemma H_degree : H.natDegree = 25 := by
  rw [H,natDegree_C_mul (by norm_num : (1300075:ℝ)⁻¹ ≠ 0)]
  exact ZPoly.poly_degree _ (by decide) (by decide)

lemma left_factor :
    ZPoly.poly coeffs + C (4194304:ℝ) = (X+1)^13 * ZPoly.poly leftQ := by
  have he : ZPoly.add coeffs [4194304] = ZPoly.mul (ZPoly.pow [1,1] 13) leftQ :=
    by decide +kernel
  have h := congrArg ZPoly.poly he
  have hp : ZPoly.poly [1,1] = X+1 := by simp [ZPoly.poly,add_comm]
  rw [ZPoly.poly_add,ZPoly.poly_mul,ZPoly.poly_pow,hp] at h
  have hc : ZPoly.poly [4194304] = C (4194304:ℝ) := by norm_num [ZPoly.poly]
  rw [hc] at h
  exact h

lemma right_factor :
    ZPoly.poly coeffs - C (4194304:ℝ) = (X-1)^13 * ZPoly.poly rightQ := by
  have he : ZPoly.add coeffs [-4194304] = ZPoly.mul (ZPoly.pow [-1,1] 13) rightQ :=
    by decide +kernel
  have h := congrArg ZPoly.poly he
  have hp : ZPoly.poly [-1,1] = X-1 := by simp [ZPoly.poly,sub_eq_add_neg,add_comm]
  rw [ZPoly.poly_add,ZPoly.poly_mul,ZPoly.poly_pow,hp] at h
  have hc : ZPoly.poly [-4194304] = -C (4194304:ℝ) := by norm_num [ZPoly.poly]
  rw [hc,← sub_eq_add_neg] at h
  exact h

lemma decomposition {P : ℝ[X]} {t : ℝ} (hm : P.Monic) (hd : P.natDegree = 32)
    (ht : t ≠ 0) (ha : (X+1)^13 ∣ P+C t) (hb : (X-1)^13 ∣ P-C t) :
    ∃ (M : ℝ[X]) (g : ℝ), M.Monic ∧ M.natDegree = 6 ∧ g ≠ 0 ∧
      P = (X^2-1)^13*M + C g * H := by
  let r : ℝ := t / 4194304
  let g : ℝ := r * 1300075
  have hg : g ≠ 0 := mul_ne_zero (div_ne_zero ht (by norm_num)) (by norm_num)
  have hrt : C r * C (4194304:ℝ) = C t := by rw [← map_mul]; congr 1; dsimp [r]; ring
  have hscale : C g * H = C r * ZPoly.poly coeffs := by
    rw [H,← mul_assoc,← map_mul,show g * (1300075:ℝ)⁻¹ = r by dsimp [g]; ring]
  have hdiv : (X+1)^13 * (X-1)^13 ∣ P-C g*H := by
    rw [hscale]
    apply endpoint_coprime.pow.mul_dvd
    · have hl : (X+1)^13 ∣ ZPoly.poly coeffs + C (4194304:ℝ) := ⟨_,left_factor⟩
      have hu := ha.sub (hl.mul_left (C r))
      rw [mul_add,hrt,add_sub_add_right_eq_sub] at hu
      exact hu
    · have hr : (X-1)^13 ∣ ZPoly.poly coeffs - C (4194304:ℝ) := ⟨_,right_factor⟩
      have hu := hb.sub (hr.mul_left (C r))
      rw [mul_sub,hrt,sub_sub_sub_cancel_right] at hu
      exact hu
  obtain ⟨M,he⟩ := hdiv
  have hh : (C g * H).natDegree < P.natDegree :=
    (natDegree_C_mul_le _ _).trans_lt (by rw [hd,H_degree]; decide)
  have hm' : ((X+1:ℝ[X])^13 * (X-1)^13).Monic := by
    simpa using ((monic_X_add_C (1:ℝ)).pow 13).mul ((monic_X_sub_C 1).pow 13)
  have hmM : M.Monic := by
    have hl := congrArg leadingCoeff he
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hh),hm.leadingCoeff,
      leadingCoeff_mul,hm'.leadingCoeff,one_mul] at hl
    exact hl.symm
  have hd' := congrArg natDegree he
  rw [natDegree_sub_eq_left_of_natDegree_lt hh,hd,hm'.natDegree_mul hmM,
    endpoint_factor_degree] at hd'
  refine ⟨M,g,hmM,by omega,hg,?_⟩
  rw [← mul_pow,show (X+1:ℝ[X])*(X-1) = X^2-1 by ring] at he
  exact sub_eq_iff_eq_add.mp he

end Hermite13

theorem candidate13_reduction (hc : Candidate 13 13) :
    ∃ (M S B L E : ℝ[X]) (g w : ℝ), M.Monic ∧ M.natDegree = 6 ∧ g ≠ 0 ∧
      Rows ((X^2-1)^13*M + C g * Hermite13.H) S B L E w := by
  obtain ⟨P,S,B,L,E,w,t,h,ht,ha,hb⟩ := hc
  obtain ⟨M,g,hm,hd,hg,he⟩ := Hermite13.decomposition h.monicP h.degreeP ht ha hb
  exact ⟨M,S,B,L,E,g,w,hm,hd,hg,he ▸ h⟩

end MF01
