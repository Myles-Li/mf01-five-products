import NLA.MF01.ChartConstraints
import NLA.MF01.ReduceSix

/-! Explicit weight-normalized polynomials for the (9,19) chart.
    The two free Hermite coordinates remain integral even when g itself is not. -/

open Polynomial IsLocalRing

namespace MF01.Hermite19

abbrev K := AlgClosureReal

noncomputable def emb := algebraMap ℝ K

lemma rest_degree : (ZPoly.poly rest).natDegree = 27 :=
  ZPoly.poly_degree _ (by decide) (by decide)

lemma scaled_H (z g : K) :
    dil z 32 (C g * ((H.map emb) - C 130712029)) =
      C (g*z^13*3985034625) * X^19 +
      C (19*g*z^5) * dil z 27 ((ZPoly.poly rest).map emb) := by
  have hr : ((ZPoly.poly rest).map emb).natDegree ≤ 27 := natDegree_map_le.trans rest_degree.le
  have hx : (X^19:K[X]).natDegree ≤ 19 := natDegree_X_pow_le _
  have h1 : C g * ((H.map emb) - C 130712029) =
      C (g*3985034625) * X^19 + C (19*g) * (ZPoly.poly rest).map emb := by
    rw [split_H,Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_C,Polynomial.map_C,map_ofNat,map_ofNat,map_ofNat,
      map_mul,map_mul]
    simp only [map_ofNat]
    ring
  rw [h1,dil_add z (show (C (g*3985034625) * X^19).natDegree ≤ 32 from
      (natDegree_C_mul_le _ _).trans (hx.trans (by decide)))
    (show (C (19*g) * (ZPoly.poly rest).map emb).natDegree ≤ 32 from
      (natDegree_C_mul_le _ _).trans (hr.trans (by decide)))]
  have h2 : dil z 19 (X^19) = X^19 := by
    have he := dil_pow z (natDegree_X_le (R:=K)) 19
    rw [dil_X] at he
    exact he
  have ha := dil_mul_C_left z 13 (g*3985034625) hx
  have hb := dil_mul_C_left z 5 (19*g) hr
  norm_num only [Nat.reduceAdd] at ha hb
  rw [ha,hb,h2,show g*3985034625*z^13 = g*z^13*3985034625 by ring]

lemma scaled_base (z : K) {M : K[X]} (hd : M.natDegree ≤ 4) :
    dil z 32 ((X+1)^9*(X-1)^19*M) =
      (X+C z)^9*(X-C z)^19*dil z 4 M := by
  have h1 : (X+1:K[X]).natDegree ≤ 1 := by simpa using (natDegree_X_add_C (1:K)).le
  have h2 : (X-1:K[X]).natDegree ≤ 1 := by simpa using (natDegree_X_sub_C (1:K)).le
  have hl : ((X+1:K[X])^9).natDegree ≤ 9 := by rw [natDegree_pow];omega
  have hr : ((X-1:K[X])^19).natDegree ≤ 19 := by rw [natDegree_pow];omega
  have hp := dil_pow z h1 9
  have hq := dil_pow z h2 19
  have hprod := dil_mul z hl hr
  have htot := dil_mul z (natDegree_mul_le_of_le hl hr) hd
  norm_num only [Nat.reduceAdd,Nat.reduceMul] at hp hq hprod htot
  rw [htot,hprod,hp,hq,dil_X_add_one,dil_X_sub_one]

lemma normal_six {M S B L E : ℝ[X]} {g t w : ℝ} (hd : M.natDegree = 4)
    (h : Rows ((X+1)^9*(X-1)^19*M+C g*H-C t) S B L E w) (z : K) :
    ∃ s b l e, Six ((X+C z)^9*(X-C z)^19*dil z 4 (M.map emb) +
      (C (emb g*z^13*3985034625)*X^19+
      C (19*emb g*z^5)*dil z 27 ((ZPoly.poly rest).map emb))) s b l e := by
  have hx := ((h.six.map emb).shift (emb t - emb g*130712029)).dilate z
  have hM : (M.map emb).natDegree ≤ 4 := natDegree_map_le.trans hd.le
  have he : (((X+1)^9*(X-1)^19*M+C g*H-C t).map emb+C (emb t-emb g*130712029)) =
      (X+1)^9*(X-1)^19*M.map emb+C (emb g)*(H.map emb-C 130712029) := by
    simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_one,Polynomial.map_C,map_sub,map_mul]
    ring
  have hp : ((X+1)^9*(X-1)^19*M.map emb).natDegree ≤ 32 := by
    apply natDegree_mul_le.trans
    have h1 : (X+1:K[X]).natDegree ≤ 1 := by simpa using (natDegree_X_add_C (1:K)).le
    have h2 : (X-1:K[X]).natDegree ≤ 1 := by simpa using (natDegree_X_sub_C (1:K)).le
    apply Nat.add_le_add _ hM
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_pow]
    omega
  have hq : (C (emb g)*(H.map emb-C 130712029)).natDegree ≤ 32 := by
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_sub_C]
    exact natDegree_map_le.trans (H_degree.le.trans (by decide))
  rw [he,dil_add z hp hq,scaled_base z hM,scaled_H] at hx
  exact ⟨_,_,_,_,hx⟩

end MF01.Hermite19
