import NLA.MF01.CrossLiftAxis

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R F I T J : V[X]}
  {γ η e lam : V}
local notation "π" => residue V

namespace Axis
variable (h : Axis r D H U K R F I T J γ η e lam)
include h

omit [CharP (ResidueField V) 13] in
lemma identity :
    r.S^2=X^26*r.Q+C γ*X^13+F+C 13*(X^13*T) := by
  rw [h.fid,h.output,h.parts]
  ring

lemma error :
    ∃ W : V[X], X^26∣W.map π ∧
      X^26*br 2 r.S r.Q+br 2 r.S F=
        X^13*(C 2*(C γ*derivative r.S))+C 13*W := by
  let W := -(C 2*(X^25*(r.S*r.Q))+C γ*(X^12*r.S)+br 2 r.S (X^13*T))
  refine ⟨W,?_,?_⟩
  · unfold W
    rw [Polynomial.map_neg,Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_mul,
      map_C,map_C,h.small,map_zero,zero_mul,add_zero,Br.map,map_ofNat π,
      Polynomial.map_mul,Polynomial.map_pow,map_X,h.chart.face.sq_root,
      Br.left_shift,Br.right_shift]
    refine ⟨-(C 2*(X^12*(D*r.Q.map π))+br 2 D (T.map π)),?_⟩
    ring
  have he := Br.first r.S
  rw [h.identity,Br.add,Br.add,Br.add,Br.shift,Br.scale,Br.power,Br.scale] at he
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,map_ofNat] at he
  unfold W
  simp only [map_ofNat]
  linear_combination he

omit [CharP (ResidueField V) 13] in
lemma weighted_derivative (i : ℕ) (hi : i<13) :
    γ*(derivative r.S).coeff i=η*((derivative J).coeff i+
      e*(γ*(X^12*H).coeff i)) := by
  have hu := congrArg derivative h.scaled
  rw [derivative_C_mul,derivative_C_mul] at hu
  have he := congrArg (fun P : V[X] => P.coeff i) hu
  rw [coeff_C_mul,coeff_C_mul] at he
  rw [h.root,map_add,derivative_mul,derivative_X_pow,Nat.cast_ofNat,
    show 13-1=12 by decide,mul_assoc,
    coeff_add,coeff_add,coeff_C_mul,coeff_X_pow_mul' (derivative H),if_neg (by omega),add_zero,h.level]
  linear_combination he

lemma primary (i : ℕ) (hi : i<13) :
    ∃ x : V, (br 2 r.S (F-C lam*r.Q)).coeff (i+13)=η*x ∧
      π x=2*(derivative (J.map π)).coeff i := by
  obtain ⟨W,hw,he⟩ := h.error
  have hu := congrArg (fun P : V[X] => P.coeff (i+13)) he
  rw [coeff_add,coeff_X_pow_mul',if_neg (by omega),zero_add,coeff_add,coeff_X_pow_mul,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,h.weighted_derivative i hi,h.level] at hu
  have hh := congrArg (fun P : V[X] => P.coeff (i+13+26)) he
  have hf : (br 2 r.S F).natDegree≤28 := Br.degree _ _ _ r.prog.degS h.fdeg
  have hd : (derivative r.S).natDegree≤16 := (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans r.prog.degS)
  rw [coeff_add,coeff_X_pow_mul,coeff_eq_zero_of_natDegree_lt
    (hf.trans_lt (by omega : 28 < i+13+26)),add_zero,coeff_add,
    show i+13+26=i+26+13 by omega,coeff_X_pow_mul,coeff_C_mul,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 16 < i+26)),mul_zero,mul_zero,
    zero_add,coeff_C_mul,h.level] at hh
  refine ⟨2*((derivative J).coeff i+e*(γ*(X^12*H).coeff i))+
    e*W.coeff (i+13)-lam*e*W.coeff (i+26+13),?_,?_⟩
  · rw [Br.sub,Br.scale,coeff_sub,coeff_C_mul,hu,hh]
    ring
  have hz : π (W.coeff (i+13))=0 := by rw [← coeff_map];exact X_pow_dvd_iff.mp hw _ (by omega)
  simp only [map_sub,map_add,map_mul π,map_ofNat π,h.small,h.ls,hz,zero_mul,mul_zero,
    add_zero,sub_zero,derivative_map,coeff_map]

end Axis
end MF01.LastGate.CrossLift
