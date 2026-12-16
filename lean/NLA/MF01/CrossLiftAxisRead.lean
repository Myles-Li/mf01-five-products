import NLA.MF01.CrossLiftAxisColumn

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R F I T J : V[X]}
  {γ η e lam : V}
local notation "π" => residue V

omit [CharP (ResidueField V) 13] in
lemma scaled_constant (c : V) (hn : η≠0) (hg : r.S^2-r.P-C c*r.Q=C η*Z) :
    ∃ T J : V[X], r.L=C η*T ∧ r.E-C c*r.Q=C η*J ∧
      Z=r.B*T+J ∧ Tests r.B Z T J := by
  have hb : r.B.natDegree=8 := natDegree_eq_of_le_of_coeff_ne_zero r.prog.degB
    (by rw [r.prog.topB];exact one_ne_zero)
  have hm := monic_of_natDegree_le_of_coeff_eq_one 8 r.prog.degB r.prog.topB
  obtain ⟨T,J,hZ,ht,hj⟩ := positive_div hm hb Z
  rw [r.prog.quotient,hZ] at hg
  have hl : r.L=C η*T := by
    apply sub_eq_zero.mp
    apply positive_unique hb
    · rw [coeff_sub,coeff_C_mul,r.prog.zeroL,ht,mul_zero,sub_zero]
    rw [show r.B*(r.L-C η*T)=C η*J-(r.E-C c*r.Q) by linear_combination hg]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hj)
      ((natDegree_sub_le _ _).trans (max_le r.prog.degE
        ((natDegree_C_mul_le _ _).trans ((Balanced.degree_Q r).le.trans (by decide))))))
  have he : r.E-C c*r.Q=C η*J := by
    rw [hl] at hg
    linear_combination hg
  have hd := r.prog.degL
  rw [hl,natDegree_C_mul hn] at hd
  refine ⟨T,J,hl,he,hZ,⟨by rw [hZ,sub_self];exact dvd_zero _,hd,ht,?_,hj,?_⟩⟩
  · have hu := r.prog.skewL
    rw [hl,coeff_C_mul,coeff_C_mul] at hu
    apply mul_left_cancel₀ hn
    linear_combination hu
  have hu := r.prog.skewE
  rw [sub_eq_iff_eq_add.mp he,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_C_mul,coeff_eq_zero_of_natDegree_lt ((Balanced.degree_Q r).trans_lt (by decide : 6<7)),
    coeff_eq_zero_of_natDegree_lt ((Balanced.degree_Q r).trans_lt (by decide : 6<8))] at hu
  apply mul_left_cancel₀ hn
  linear_combination hu


namespace Axis
variable (h : Axis r D H U K R F I T J γ η e lam)
include h

omit [CharP (ResidueField V) 13] in
lemma lowI : X^13∣I.map π-pascal (π r.z)*D^2 := by
  have hk := h.correction
  rw [h.parts,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X] at hk
  obtain ⟨W,hw⟩ := pascal_mod h.pascal
  exact ⟨W*D^2-T.map π,by linear_combination hk+D^2*hw⟩

lemma axis_tests :
    ∃ (x : ResidueField V) (A S : V[X]), (x≠0 ∨ π e≠0) ∧ (x≠0 → J.map π≠0) ∧ r.L=C η*A ∧
      Tests (r.B.map π)
        (C x*direct (D.coeff 2) (D.coeff 1)-C (π e)*(pascal (π r.z)*D^2))
        (A.map π) (S.map π) := by
  obtain ⟨Y,x,hy,hx,hn,hj⟩ := h.column
  have hg : r.S^2-r.P-C (r.z^26+lam)*r.Q=C η*(Y-C e*I) := by
    rw [h.fid,h.level,map_mul C η] at hy
    rw [map_add]
    linear_combination hy
  obtain ⟨A,B,ha,-,hz,hb⟩ := scaled_constant _ h.en hg
  refine ⟨x,A,B,hn,hj,ha,tests_mod hb hz ?_⟩
  obtain ⟨W,hw⟩ := h.lowI
  refine ⟨-C (π e)*W,?_⟩
  rw [Polynomial.map_sub,Polynomial.map_mul,hx,map_C]
  linear_combination -C (π e)*hw

end Axis
end MF01.LastGate.CrossLift
