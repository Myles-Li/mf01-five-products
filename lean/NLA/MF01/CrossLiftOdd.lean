import NLA.MF01.CrossLiftCorrection

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {z γ : V} {R K A : V[X]} {r : LocalData V 13 13}
local notation "ρ" => Thick.red V

lemma odd_cofactor (h : Balanced.H z=C (z^12)*X^13+C 13*A)
    (i : ℕ) (hi : 7≤ i) (hi' : i≤12) :
    ∃ q : V, (i:V)*(A.coeff i-z^12*(tail z).coeff i)=13*q := by
  have hb : block z 12 12=expand V 2 ((X+C (-(z^2)))^12) := by
    rw [Balanced.block_eq,map_pow (expand V 2),map_add,expand_X,expand_C,map_neg,sub_eq_add_neg]
  have he := congrArg (fun P : V[X] => P.coeff (i-1)) (primitive_derivative h)
  rw [hb,coeff_derivative,coeff_sub,coeff_expand (by decide : 0<2),
    coeff_X_add_C_pow,coeff_C_mul_X_pow,Nat.sub_add_cancel (by omega)] at he
  simp only [tail,coeff_add,coeff_C_mul_X_pow]
  interval_cases i <;> norm_num [Nat.choose] at he
  · exact ⟨-18*z^18,by norm_num;linear_combination he⟩
  · exact ⟨0,by norm_num;linear_combination he⟩
  · exact ⟨36*z^16,by norm_num;linear_combination he⟩
  · exact ⟨0,by norm_num;linear_combination he⟩
  · exact ⟨-66*z^14,by norm_num;linear_combination he⟩
  exact ⟨0,by norm_num;linear_combination he⟩

omit [CharP (ResidueField V) 13] in
lemma tail_map (z : V) : (tail z).map ρ=tail (ρ z) := by
  simp only [tail,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,
    map_mul ρ,map_pow ρ,map_ofNat ρ]

lemma odd_low (h : Balanced.H z=C (z^12)*X^13+C 13*A)
    (i : ℕ) (hi : 7≤ i) (hi' : i≤12) :
    (A.map ρ).coeff i=(ρ z)^12*(tail (ρ z)).coeff i := by
  obtain ⟨q,hq⟩ := odd_cofactor h i hi hi'
  have hu : IsUnit (i:V) := by
    rw [← residue_ne_zero_iff_isUnit,map_natCast]
    exact fun hn => (by have h13 := (CharP.cast_eq_zero_iff (ResidueField V) 13 i).mp hn;omega)
  have he := congrArg ρ hq
  rw [map_mul,map_mul ρ 13,map_ofNat,Thick.prime,zero_mul,map_sub,map_mul,map_pow] at he
  rw [← tail_map,coeff_map,coeff_map]
  exact sub_eq_zero.mp ((hu.map ρ).mul_right_eq_zero.mp he)

namespace Correction
variable (h : Correction r K R γ)
include h

lemma low (i : ℕ) (hi : 7≤ i) (hi' : i≤12) (hb : block r.z 13 13=X^26-C (r.z^26)+C 13*R) :
    (K.map ρ).coeff i=(entire (ρ r.z)*r.Q.map ρ+C (ρ γ)*tail (ρ r.z)).coeff i := by
  obtain ⟨k,A,hg,hk,ha⟩ := h
  rw [hk,entire_exact hb,Polynomial.map_add,Polynomial.map_mul,entire_map,
    Polynomial.map_mul,map_C,coeff_add,coeff_C_mul,odd_low ha i hi hi',hg,
    coeff_add,coeff_C_mul,map_mul,map_pow,mul_assoc]

lemma times_gamma (hb : block r.z 13 13=X^26-C (r.z^26)+C 13*R)
    (hz : IsUnit (ρ r.z)) (hg : ρ γ^2=0) :
    C (ρ γ)*K.map ρ=C (ρ γ)*(entire (ρ r.z)*r.Q.map ρ) := by
  obtain ⟨k,A,he,hk,-⟩ := h
  have hs : ρ γ*ρ k=0 := by
    apply (hz.pow 12).mul_right_cancel
    rw [zero_mul,mul_assoc,← map_pow,← map_mul,← he,← sq,hg]
  rw [hk,entire_exact hb,Polynomial.map_add,Polynomial.map_mul,entire_map,
    Polynomial.map_mul,map_C,mul_add,← mul_assoc (C (ρ γ)) (C (ρ k)),← map_mul,hs,
    map_zero,zero_mul,add_zero]

end Correction
end MF01.LastGate.CrossLift
