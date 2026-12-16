import NLA.MF01.CrossLiftLevels

/-! The two possible leading contributions to the exact gap. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] [CharP F 13]

lemma frob_const (D : F[X]) : X^13∣D^13-C ((D.coeff 0)^13) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have he : X∣D-C (D.coeff 0) := by
    rw [X_dvd_iff,coeff_sub,coeff_C_zero,sub_self]
  rw [map_pow,← sub_pow_char (p:=13)]
  exact pow_dvd_pow_of_dvd he _

lemma inverse_square {D J : F[X]} (hc : D.coeff 0≠0)
    (hh : X^13∣C 2*(D*J)-1) (a : F) :
    X^13∣C a*J^2-C (a/(4*(D.coeff 0)^13))*D^11 := by
  obtain ⟨Q,hq⟩ := hh
  obtain ⟨R,hr⟩ := frob_const D
  let b := a/(4*(D.coeff 0)^13)
  have h4 : (4:F)≠0 := by
    rw [show (4:F)=2^2 by norm_num]
    exact pow_ne_zero 2 two_unit13
  have ha : C a=C b*4*C ((D.coeff 0)^13) := by
    rw [← map_ofNat C 4,← map_mul,← map_mul,mul_assoc]
    exact congrArg C (div_mul_cancel₀ _ (mul_ne_zero h4 (pow_ne_zero _ hc))).symm
  refine ⟨C b*(D^11*(2*D*J+1)*Q-4*J^2*R),?_⟩
  rw [map_ofNat] at hq
  rw [ha]
  change C b*4*C ((D.coeff 0)^13)*J^2-C b*D^11=_
  linear_combination C b*D^11*(2*D*J+1)*hq-4*C b*J^2*hr

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R J : V[X]}
  {γ s t u η a b : V}
local notation "π" => residue V

namespace Levels
variable (h : Levels r D H U K R J γ s t u η a b)
include h

lemma column : X^13∣C (π a)*(J.map π)^2-C (π a/(4*(D.coeff 0)^13))*D^11 := by
  by_cases ha : π a=0
  · rw [ha,zero_div,map_zero,zero_mul,zero_mul,sub_zero]
    exact dvd_zero _
  exact inverse_square h.nonzero (h.inverse ha) _

omit [CharP (ResidueField V) 13] in
lemma gap_low (i : ℕ) (hi : i<13) :
    (r.S^2-r.P-C (r.z^26)*r.Q).coeff i=η*(C a*J^2-C b*K).coeff i := by
  rw [h.bottom i hi,h.rescale,mul_pow,← map_pow,h.square,h.second,
    coeff_sub,coeff_C_mul,coeff_C_mul,coeff_sub,coeff_C_mul,coeff_C_mul]
  ring

lemma scaled_gap :
    ∃ Z : V[X], r.S^2-r.P-C (r.z^26)*r.Q=C η*Z ∧
      X^13∣Z.map π-(C (π a/(4*(D.coeff 0)^13))*D^11-C (π b)*(R.map π*D^2)) := by
  have hd : (r.S^2-r.P-C (r.z^26)*r.Q).natDegree≤12 :=
    (natDegree_sub_le _ _).trans (max_le r.prog.degG
      ((natDegree_C_mul_le _ _).trans ((Balanced.degree_Q r).le.trans (by decide))))
  have hh : C η∣r.S^2-r.P-C (r.z^26)*r.Q := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i<13
    · rw [h.gap_low i hi]
      exact dvd_mul_right _ _
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 12 < i))]
    exact dvd_zero _
  obtain ⟨Z,hZ⟩ := hh
  refine ⟨Z,hZ,?_⟩
  rw [X_pow_dvd_iff]
  intro i hi
  have he := h.gap_low i hi
  rw [hZ,coeff_C_mul] at he
  have hz := congrArg π (mul_left_cancel₀ h.en he)
  rw [← coeff_map,← coeff_map,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    map_C,map_C,Polynomial.map_pow,h.correction,coeff_sub,coeff_dvd_sub h.column hi] at hz
  rw [coeff_sub,hz,coeff_sub,sub_self]

end Levels
end MF01.LastGate.CrossLift
