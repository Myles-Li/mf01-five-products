import NLA.MF01.CrossLiftAxisLock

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
lemma fourth {χ w : V} {Y L : V[X]} (hg : γ=χ*w)
    (hj : r.B^2-r.S=C χ*L) (hy : F-C lam*r.Q=C η*Y) :
    ∃ W : V[X], C χ*(C 2*r.S*br 2 r.B L+C w*br 4 r.B (X^13))=
      -(X^26*br 4 r.B r.Q+C lam*br 4 r.B r.Q)+C η*W := by
  let W := -(C (2*e)*(X^25*(r.B*r.Q))+br 4 r.B Y+C e*br 4 r.B (X^13*T))
  have he := Br.second r.B r.S
  rw [hj,derivative_C_mul] at he
  have hf := sub_eq_iff_eq_add.mp hy
  rw [h.identity,hf,Br.add,Br.add,Br.add,Br.add,Br.shift,Br.scale,Br.scale,Br.scale,
    Br.scale,show ((26:ℕ):V)=2*13 by norm_num,h.level,hg] at he
  refine ⟨W,?_⟩
  unfold W
  simp only [map_mul C] at he ⊢
  unfold br at he ⊢
  linear_combination he

lemma tilted {χ w s : V} {L : V[X]} (hn : χ≠0) (hg : γ=χ*w)
    (hj : r.B^2-r.S=C χ*L) (hs : η=γ*s) (hz : π s=0)
    (i : ℕ) (hi : 14≤ i) (hi' : i<26) :
    (C 2*(r.S.map π)*br 2 (r.B.map π) (L.map π)-
      C (4*π w)*(X^13*derivative (r.B.map π))).coeff i=0 := by
  obtain ⟨Y,hy⟩ := h.divide
  obtain ⟨W,hW⟩ := h.fourth hg hj hy
  have he := congrArg (fun P : V[X] => P.coeff i) hW
  have hd : (br 4 r.B r.Q).natDegree≤13 :=
    Br.degree' (n:=7) (m:=5) _ _ _ r.prog.degB (Balanced.degree_Q r).le
  rw [coeff_C_mul,coeff_add (-(X^26*br 4 r.B r.Q+C lam*br 4 r.B r.Q)),coeff_neg,
    coeff_add (X^26*br 4 r.B r.Q),coeff_X_pow_mul',if_neg (by omega),
    coeff_C_mul,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 13 < i)),
    mul_zero,add_zero,neg_zero,zero_add,coeff_C_mul,hs,hg,mul_assoc χ w s,mul_assoc χ] at he
  have hh := congrArg π (mul_left_cancel₀ hn he)
  rw [← coeff_map,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_mul,Br.map,Br.map,map_C,map_C,map_ofNat π,map_ofNat π,Polynomial.map_pow,
    map_X,map_mul π (w*s),map_mul π w,hz,mul_zero,zero_mul,Br.power,CharP.cast_eq_zero,
    map_zero,zero_mul,zero_sub] at hh
  rw [← hh]
  congr 1
  rw [map_mul C]
  ring

end Axis
end MF01.LastGate.CrossLift
