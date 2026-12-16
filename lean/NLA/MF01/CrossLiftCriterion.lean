import NLA.MF01.CrossLiftRank

open Polynomial
namespace MF01.LastGate.CrossLift
variable {R F : Type*} [CommRing R] [Field F] [CharP R 13] [CharP F 13]
    {ρ : R →+* F} {z g f : R} {H A M B : R[X]}

theorem Point.impossible (h : Point ρ z g f H A M B) (hρ : Chain ρ)
    (hr : Rank (initial ρ z f H A M B)) : False := by
  obtain ⟨σ,hσ⟩ := h.conjugate
  obtain ⟨d,dz,dg,df,dH,dA,dM,dB,hv⟩ := h.variation hσ hρ
  have he := hv.slope h hσ.null
  have hp : Good (initial ρ z f H A M B) := by
    refine ⟨?_,natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans h.degB) ?_⟩
    · rw [initial,coeff_map]
      exact (h.hc.map ρ).ne_zero
    rw [initial,coeff_map,h.topB,map_one]
    exact one_ne_zero
  have hh := hr.kill hp ⟨_,_,_,he,rfl,by funext i;fin_cases i <;> rfl⟩
  obtain ⟨hD,hy,hf,hg,hA,hM,hB,-⟩ := he.zero_input hp hh
  exact hv.tangent ((mul_eq_zero.mp hy).resolve_left
    (mul_ne_zero two_unit13 (h.unit.map ρ).ne_zero)) hg hf hD hA hM hB

end MF01.LastGate.CrossLift
