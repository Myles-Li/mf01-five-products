import NLA.MF01.TwinsLeftFinal

/-! Two linear functionals which cancel the right cubic exactly, before reduction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


def phiRow (J : Row → R) : R := 24*J .sixth+15*J .fifth+2*J .skew
def psiRow (J : Row → R) : R := 12*J .sixth+5*J .fifth

lemma plane_sums {J : R[X]} (B : R[X]) (hd : J.natDegree≤6) :
    phiRow (project B J) = J.coeff 1+J.coeff 3-(taylor 1 J).coeff 1+
      2*(taylor 1 J).coeff 2-2*(B.coeff 7+4)*J.coeff 4 ∧
    psiRow (project B J) = 3*J.coeff 1+4*J.coeff 2+3*J.coeff 3-
      3*(taylor 1 J).coeff 1+2*(taylor 1 J).coeff 2 := by
  have hh : rem8 B J=J := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),map_zero,
      zero_mul,sub_zero]
  simp only [phiRow,psiRow,project,hh]
  have he : J=pack 7 J.coeff := by
    ext i
    rw [coeff_pack]
    split
    · rfl
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  rw [congrArg (taylor 1) he]
  simp only [pack,Finset.sum_range_succ,Finset.sum_range_zero,map_add,map_zero,taylor_mul,
    taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  constructor <;> ring

end MF01.LastGate.ContactLift.Ends.Twins
