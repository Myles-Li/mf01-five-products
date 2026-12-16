import NLA.MF01.JetEvenSquareCheck19
import NLA.MF01.JetOriginal19

/-! The full even-square table gives a solution of the three
    designated equations in every relevant truncated local algebra. -/
open Polynomial
namespace MF01.JetRadix.Bucket.EvenSquare

set_option maxRecDepth 22000


variable {R : Type*} [CommRing R] (z a b : R)

theorem first : system.normal 27 4 data.m ∧
    ∀ i : Fin 28, cut 2 (data.m.getD i.val []) =
      if i.val=0 then [(⟨0,0,0,0⟩,2*data.d)] else [] := by
  unfold System.normal
  decide +kernel

lemma linear : (sum z a b 27 data.m).coeff 2=2*(data.d:R) := by
  rw [JetRadix.sum,finsetSum_coeff,Finset.sum_eq_single_of_mem 0
    (show 0 ∈ Finset.range (27+1) by simp)]
  · have ht := first.2 ⟨0,by decide⟩
    have hu := eval_cut z a b (data.m.getD 0 []) 2
    change cut 2 (data.m.getD 0 [])=if (0:ℕ)=0 then _ else _ at ht
    rw [ht,if_pos rfl] at hu
    apply C_injective
    rw [apply,← hu]
    simp only [JetRadix.eval,JetRadix.val,pow_zero,mul_one,one_mul,Int.cast_mul,
      Int.cast_ofNat,add_zero,monomial_zero_left]
  intro i hi ne
  have ht := first.2 ⟨i,Finset.mem_range.mp hi⟩
  have hu := eval_cut z a b (data.m.getD i []) 2
  change cut 2 (data.m.getD i [])=if i=0 then _ else _ at ht
  rw [ht,if_neg ne] at hu
  apply C_injective
  rw [apply,← hu,JetRadix.eval,map_zero]



noncomputable def out (f : Seq) (t : R) := sum z a b 27 f*C t

theorem normalized {t : R} (ht : t*(data.d:R)=1) (hv : Negligible z a b 27) :
    (out z a b data.m t).natDegree ≤ 4 ∧
    (out z a b data.m t).coeff 0=1 ∧
    (out z a b data.m t).coeff 2=2 ∧
    Rows 1 (original z a b (out z a b data.m t))
      (out z a b data.s t) (out z a b data.b t) (out z a b data.l t)
      (sum z a b 27 data.r17*X^19*C t)
      ((sum z a b 27 data.r21).coeff 0*t) ((sum z a b 27 data.r25).coeff 0*t) := by
  have he := system.normal_eval z a b (f:=data.m) (degree:=4) (d:=27) first.1
  refine ⟨?_,?_,?_,System.normalized z a b (p:=system) (by decide) rfl rfl ht hv accepted tested⟩
  · exact natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact he.2)
  · rw [out,coeff_mul_C,he.1,mul_comm,ht]
  rw [out,coeff_mul_C,linear,mul_assoc,mul_comm (data.d:R),ht,mul_one]

end MF01.JetRadix.Bucket.EvenSquare
