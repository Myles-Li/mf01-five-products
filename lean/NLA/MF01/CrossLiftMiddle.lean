import NLA.MF01.CrossLiftExpansion
import NLA.MF01.CrossLiftReduce

/-! The middle and low coefficient bands in the original variable. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

structure Split (r : LocalData V 13 13) (D : (ResidueField V)[X])
    (H U K R : V[X]) (γ : V) : Prop where
  chart : Chart r D
  param : γ≠0
  small : π γ=0
  root : r.S=X^13*H+U
  degree : U.natDegree≤12
  high : H.map π=D
  low : U.map π=0
  output : r.P=(X^26-C (r.z^26))*r.Q+C γ*X^13+C 13*K
  correction : K.map π=R.map π*D^2
  pascal : block r.z 13 13=X^26-C (r.z^26)+C 13*R
  deriv : derivative R=2*X*block r.z 12 12-2*X^25

variable {r : LocalData V 13 13} {D : (ResidueField V)[X]}
    {H U K R : V[X]} {γ : V}

lemma Chart.split (h : Chart r D) : ∃ H U K R γ, Split r D H U K R γ := by
  let H := r.S /ₘ X^13
  let U := r.S %ₘ X^13
  have hs : r.S=X^13*H+U := by
    rw [add_comm]
    exact (modByMonic_add_div r.S (X^13)).symm
  have hd : U.natDegree≤12 := by
    have hh := natDegree_modByMonic_lt r.S (monic_X.pow 13)
      (by intro he;apply_fun natDegree at he;rw [natDegree_X_pow,natDegree_one] at he;contradiction)
    rw [natDegree_X_pow] at hh
    exact Nat.le_of_lt_succ hh
  have hm : X^13*D=X^13*H.map π+U.map π := by
    rw [← h.face.sq_root,hs,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X]
  have hu : U.map π=0 := by
    have hv : X^13∣U.map π := ⟨D-H.map π,by linear_combination -hm⟩
    ext i
    rw [coeff_zero]
    by_cases hi : i<13
    · exact X_pow_dvd_iff.mp hv i hi
    exact coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (hd.trans_lt (by omega)))
  rw [hu,add_zero] at hm
  obtain ⟨k,hk,h0,-,hp⟩ := h.integral_parameter
  obtain ⟨R,hR,hR'⟩ := block_corr r.z
  obtain ⟨J,hJ⟩ := primitive_corr r.z
  refine ⟨H,U,R*r.Q+C k*J,R,k*r.z^12,h,mul_ne_zero hk (pow_ne_zero _ r.hz),
    by rw [map_mul,h0,zero_mul],hs,hd,(mul_left_cancel₀ (pow_ne_zero 13 X_ne_zero) hm).symm,
    hu,?_,?_,hR,hR'⟩
  · rw [hp,← Balanced.block_eq,hR,hJ,map_mul]
    ring
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,h.square,map_C,h0,map_zero,
    zero_mul,add_zero]

namespace Split
variable (s : Split r D H U K R γ)
include s
omit [CharP (ResidueField V) 13]

lemma identity :
    r.S^2-r.P=X^26*(H^2-r.Q)+X^13*(C 2*(H*U)-C γ)+
      (U^2-C 13*K)+C (r.z^26)*r.Q := by
  rw [s.root,s.output,map_ofNat,map_ofNat]
  ring

lemma middle (i : ℕ) (hi : i<13) :
    2*(H*U).coeff i+(U^2).coeff (i+13)=(C γ).coeff i+13*K.coeff (i+13) := by
  have he := coeff_eq_zero_of_natDegree_lt (r.prog.degG.trans_lt (by omega : 12 < i+13))
  rw [s.identity,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_sub,coeff_C_mul,
    coeff_X_pow_mul',if_neg (by omega : ¬26≤ i+13),coeff_X_pow_mul,coeff_sub,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt ((Balanced.degree_Q r).trans_lt (by omega : 6 < i+13))] at he
  linear_combination he

lemma bottom (i : ℕ) (hi : i<13) :
    (r.S^2-r.P-C (r.z^26)*r.Q).coeff i=(U^2-C 13*K).coeff i := by
  rw [s.identity,add_sub_cancel_right,coeff_add,coeff_add,
    coeff_X_pow_mul',coeff_X_pow_mul',if_neg (by omega),if_neg (by omega),zero_add,zero_add]

end Split
end MF01.LastGate.CrossLift
