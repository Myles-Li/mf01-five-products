import NLA.MF01.WholeEnd7
import NLA.MF01.Normalize7

/-! The terms of degrees 0 through 6 do not affect any of the six obstructions. -/
open Polynomial
namespace MF01
variable {K : Type*} [Field K] {P S B L E Q : K[X]}

lemma Six.agree_high (h : Six P S B L E) (hq : Q.natDegree ≤ 32)
    (he : ∀ i, i ≤ 25 → P.coeff (32-i) = Q.coeff (32-i)) :
    Six Q S B L (E+(P-Q)) := by
  have hd : (P-Q).natDegree ≤ 6 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    by_cases hi' : i ≤ 32
    · simpa only [Nat.sub_sub_self hi'] using he (32-i) (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (h.degP.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega))]
  refine ⟨hq,(he 0 (by decide)).symm.trans h.topP,h.degS,h.topS,h.degB,h.topB,?_,
    h.degJ,?_,h.degL,h.zeroL,h.skewL,
    natDegree_add_le_of_degree_le h.degE (hd.trans (by decide)),?_⟩
  · rw [show S^2-Q=S^2-P+(P-Q) by ring]
    exact natDegree_add_le_of_degree_le h.degG (hd.trans (by decide))
  · rw [← add_assoc,← h.quotient]
    ring
  · rw [coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<7)),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),add_zero,add_zero,h.skewE]

namespace Whole7
open Terms19 (Point)
variable [CharZero K]

def Vanish (x : Point K) : Prop :=
  atV x raw.j 9 = 0 ∧ atV x raw.g 17 = 0 ∧ atV x raw.g 18 = 0 ∧
  atV x raw.g 19 = 0 ∧ atV x raw.e 21 = 0 ∧ atV x raw.e 25 = 0

lemma of_high (x : Point K) (h : Six P S B L E)
    (hp : ∀ i, i ≤ 25 → P.coeff (32-i) = atV x raw.p i) : Vanish x := by
  have hd : (rev x raw.p).natDegree ≤ 32 := deg_rev x (by decide)
  have hq : (reflect 32 (rev x raw.p)).natDegree ≤ 32 :=
    natDegree_reflect_le.trans (max_le le_rfl hd)
  refine six_rows x (h.agree_high hq ?_) reflect_reflect
  intro i hi
  rw [coeff_reflect,revAt_le (by omega),Nat.sub_sub_self (by omega : i≤32),
    coeff_rev,hp i hi]

end Whole7
end MF01
