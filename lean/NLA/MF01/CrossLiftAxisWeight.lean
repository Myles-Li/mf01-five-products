import NLA.MF01.CrossLiftAxisRead

open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] {z w x y : F} {D B A T : F[X]}

def Along (D B A : F[X]) : Prop :=
  ∀ i : Row, project B (A^2) i=project B (D^2) i*project B (A^2) .sixth

lemma Along.dilate (h : Along D B T) (w : F) (hd : D.natDegree≤3)
    (hb : B.natDegree≤8) (ht : T.natDegree≤4) :
    Along (dil w 3 D) (dil w 8 B) (dil w 25 T) := by
  have hm : (D^2).natDegree≤6 := by rw [natDegree_pow];omega
  intro i
  have hT : T.natDegree≤25 := ht.trans (by decide)
  have hQ : (T^2).natDegree≤50 := by rw [natDegree_pow];omega
  have he := h i
  cases i <;>
    simp only [project,coeff_eq_zero_of_natDegree_lt (hm.trans_lt (by decide : 6<8)),rem8,coeff_sub,coeff_C_mul,
      ← dil_pow w hT 2,← dil_pow w hd 2,dil_coeff w hm,dil_coeff w hQ,dil_coeff w hb] at he ⊢
  · norm_num
    linear_combination w^44*he
  · norm_num
    linear_combination w^45*he
  norm_num
  linear_combination w^47*he


lemma direct_deg (a b : F) : (direct a b).natDegree≤13 := by
  unfold direct
  compute_degree
  decide

lemma direct_dil (w : F) (hd : D.natDegree≤3) :
    dil w 13 (direct (D.coeff 2) (D.coeff 1))=
      direct ((dil w 3 D).coeff 2) ((dil w 3 D).coeff 1) := by
  ext i
  rw [dil_coeff w (direct_deg _ _),dil_coeff w hd,dil_coeff w hd]
  simp only [direct,coeff_sub,coeff_C_mul_X_pow]
  by_cases h : i=11
  · rw [h];norm_num
  by_cases k : i=12
  · rw [k];norm_num;ring
  simp only [if_neg h,if_neg k,sub_zero,zero_mul]

noncomputable def axisPair (z : F) (D : F[X]) (x y : F) :=
  C x*direct (D.coeff 2) (D.coeff 1)-C y*(pascal z*D^2)

lemma Tests.axis_dil (h : Tests B (axisPair z D x y) T A)
    (w : F) (hd : D.natDegree≤3) (hb : B.natDegree≤8) :
    Tests (MF01.dil w 8 B) (axisPair (z*w) (MF01.dil w 3 D) (x*w^20) (y*w))
      (MF01.dil w 25 T) (MF01.dil w 33 A) := by
  have hm : (D^2).natDegree≤6 := by rw [natDegree_pow];omega
  have h1 := direct_deg (D.coeff 2) (D.coeff 1)
  have h2 := natDegree_mul_le_of_le (pascal_degree z) hm
  have h3 := (natDegree_C_mul_le x _).trans (h1.trans (by decide : 13≤33))
  have h4 := (natDegree_C_mul_le y _).trans (h2.trans (by decide : 26+6≤33))
  have he := h.dil hb ((natDegree_sub_le _ _).trans (max_le h3 h4)) w
  unfold axisPair at he
  rw [dil_sub w h3 h4,dil_mul_C_left w 20 x h1,dil_mul_C_left w 1 y h2,
    direct_dil w hd,dil_mul w (pascal_degree z) hm,pascal_dil,dil_pow w hd 2,pow_one] at he
  exact he

end MF01.LastGate.CrossLift
