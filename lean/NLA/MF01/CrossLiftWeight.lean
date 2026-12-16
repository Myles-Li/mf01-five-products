import NLA.MF01.CrossLiftDil

open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] {z w α β : F} {D B T J : F[X]}

lemma Necessary.dilate (h : Necessary z D B α β T J) (hw : w≠0)
    (hd : D.natDegree≤3) (hb : B.natDegree≤8) :
    Necessary (z*w) (dil w 3 D) (dil w 8 B) α (β*w) (dil w 25 T) (dil w 33 J) := by
  have hm : (D^2).natDegree≤6 := by rw [natDegree_pow];omega
  have hc : (columns z D α β).natDegree≤33 := by
    unfold columns
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_C_mul_le _ _).trans ?_)
      ((natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le (pascal_degree z) hm).trans
        (by decide)))
    rw [natDegree_pow];omega
  have ht := h.tests.dil hb hc w
  rw [columns_dil w z α β hd] at ht
  refine ⟨h.nonzero.imp_right (fun hn => mul_ne_zero hn hw),ht,?_⟩
  intro i
  have hT : T.natDegree≤25 := h.tests.degT.trans (by decide)
  have hQ : (T^2).natDegree≤50 := by rw [natDegree_pow];omega
  have he := h.parallel i
  cases i <;>
    simp only [project,coeff_eq_zero_of_natDegree_lt (hm.trans_lt (by decide : 6<8)),rem8,coeff_sub,coeff_C_mul,
      ← dil_pow w hT 2,← dil_pow w hd 2,dil_coeff w hm,dil_coeff w hQ,dil_coeff w hb] at he ⊢
  · norm_num
    linear_combination w^44*he
  · norm_num
    linear_combination w^45*he
  norm_num
  linear_combination w^47*he

end MF01.LastGate.CrossLift
