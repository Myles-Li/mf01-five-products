import NLA.MF01.TwinsGlobalLower

/-! A transverse combination kills both quadratic endpoint jets.
The centering correction in the sixth coordinate is a double zero. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom

variable {R : Type*} [CommRing R]
variable {B J : R[X]} {l : R}

lemma transverse_sums (hd : J.natDegree≤6) :
    J.coeff 5+3*J.coeff 6=6*((taylor 1 J).coeff 0-J.coeff 0)-
      3*(J.coeff 1+(taylor 1 J).coeff 1)-J.coeff 2+(taylor 1 J).coeff 2 ∧
    J.coeff 4-3*J.coeff 6=15*(J.coeff 0-(taylor 1 J).coeff 0)+
      8*J.coeff 1+7*(taylor 1 J).coeff 1+3*J.coeff 2-2*(taylor 1 J).coeff 2 ∧
    2*J.coeff 3+4*J.coeff 4+6*J.coeff 5+8*J.coeff 6=
      4*(J.coeff 0-(taylor 1 J).coeff 0)+2*(J.coeff 1+(taylor 1 J).coeff 1) := by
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
  exact ⟨by ring,by ring,by ring⟩

noncomputable def transverse (l : R) (A : Row → R) := tilt l A .skew+6*tilt l A .fifth

lemma transverse_formula (hd : J.natDegree≤6) (hb : B.coeff 7=4*l) :
    tilt l (project B J) .fifth=J.coeff 5+3*J.coeff 6-3*(l+1)*J.coeff 6 ∧
    transverse l (project B J)=4*(J.coeff 0-(taylor 1 J).coeff 0)+
      2*(J.coeff 1+(taylor 1 J).coeff 1)-4*(l+1)*(J.coeff 4-3*J.coeff 6)+
      10*(l+1)^2*(l-2)*J.coeff 6 := by
  have hh : rem8 B J=J := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),
      map_zero,zero_mul,sub_zero]
  simp only [transverse,tilt,project,hh,hb]
  exact ⟨by ring,by linear_combination (transverse_sums hd).2.2⟩

end MF01.LastGate.ContactLift.Ends.Twins
