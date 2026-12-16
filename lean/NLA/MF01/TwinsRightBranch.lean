import NLA.MF01.TwinsPulse

/-! The remaining right coefficient is divisible by t and its first
normalized value has square 10 x^6. No sign is chosen. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {P U N : V[X]} {t a b u v y z η : V} {x j : ResidueField V}
variable [CharP (ResidueField V) 13]

lemma Signal.branch (s : Signal t P x a b U N u v y z η) (ht : t≠0) (hm : P.Monic)
    (hp : π (P.coeff 1)=x^7) (hx : x≠0) :
    ∃ β : V, b=t*β ∧ (π β)^2=10*x^6 := by
  obtain ⟨W,hW,hw⟩ := s.pulse ht hm
  obtain ⟨h0,h1⟩ := pulse_low P a b
  rw [hW,coeff_C_mul] at h0 h1
  have he : (168*P.coeff 1)*b^2=t^2*(15*a*W.coeff 0-14*b*W.coeff 1) := by
    linear_combination 14*b*h1-15*a*h0
  have hv : π (168*P.coeff 1)≠0 := by
    rw [map_mul,map_ofNat,hp]
    refine mul_ne_zero ?_ (pow_ne_zero _ hx)
    exact_mod_cast (show ((168:ℕ):ResidueField V)≠0 from fun hz => (by decide : ¬13∣168)
      ((CharP.cast_eq_zero_iff _ 13 168).mp hz))
  obtain ⟨r,hr,hr'⟩ := solve_entry hv he
  obtain ⟨β,hβ⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (n:=2) (by decide)).mp
    (show t^2∣b^2 from ⟨_,hr⟩)
  rw [hβ,mul_pow] at hr
  have hb := mul_left_cancel₀ (pow_ne_zero 2 ht) hr
  refine ⟨β,hβ,?_⟩
  rw [← map_pow,hb]
  apply mul_left_cancel₀ hv
  have hf : π (W.coeff 0)= -10*π u := by rw [← coeff_map,hw,coeff_C_zero]
  simp only [map_mul,map_sub,map_ofNat,hp,s.linear,s.small,hf,s.lead6] at hr' ⊢
  linear_combination hr'-210*x^13*(Outer.thirteen (R:=ResidueField V))

omit [CharP (ResidueField V) 13] in
lemma right_first {W : (ResidueField V)[X]} (hr : Read (P.map π) W (two x 0) 0 j) :
    π (P.coeff 1)=x^7 := by
  have hh := coeff_dvd_sub hr.octic (by decide : 7<10)
  rw [coeff_reflect,revAt_le (by decide : 7≤8),coeff_map,two,quad_coeff] at hh
  norm_num [Finset.sum_range_succ,Nat.choose] at hh
  exact hh

end MF01.LastGate.ContactLift.Ends.Twins
