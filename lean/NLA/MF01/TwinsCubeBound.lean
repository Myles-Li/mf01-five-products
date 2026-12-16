import NLA.MF01.TwinsInnerRight

/-! Compare the second right scale with t. If its cube were strictly
smaller than t, both normalized readings would vanish. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}


lemma InnerRight.six (a : InnerRight z s P U) :
    (z.Q^2).coeff 6=s^10*(P^2).coeff 6 := by
  rw [a.octic.sq_coeff,mul_comm]

lemma InnerRight.seven (a : InnerRight z s P U) :
    (z.Q^2).coeff 7=s^9*(P^2).coeff 7 := by
  rw [a.octic.sq_coeff,mul_comm]

lemma InnerRight.cube_bound [CharP (ResidueField V) 13]
    (a : InnerRight z s P U) (h : Flexible z I) (h4 : ((z.P.map π)^2).coeff 4≠0) :
    s^3∣z.t := by
  rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total
    (s^3) z.t with hh|⟨v,hv⟩
  · exact hh
  have six : AtOrder (z.t^2) ((z.Q^2).coeff 6) 0 := by
    refine ⟨v^2*s^4*(P^2).coeff 6,?_,?_⟩
    · rw [a.six,show s^10=(s^3)^2*s^4 by ring,hv];ring
    rw [map_mul,map_mul,map_pow π s,a.small,zero_pow (by decide : (4:ℕ)≠0),mul_zero,zero_mul]
  have hu : π v≠0 := by
    intro hz
    apply h.rigid h4 six
    refine ⟨v^3*(P^2).coeff 7,?_,?_⟩
    · rw [a.seven,show s^9=(s^3)^3 by ring,hv];ring
    rw [map_mul,map_pow,hz,zero_pow (by decide : (3:ℕ)≠0),zero_mul]
  obtain ⟨w,hw⟩ := ((residue_ne_zero_iff_isUnit _).mp hu).exists_right_inv
  exact ⟨w,by rw [hv,mul_assoc,hw,mul_one]⟩

lemma InnerRight.vanish (a : InnerRight z s P U) (i : ℕ) (hi : 8 ≤ i) (hj : i<14) :
    (P^2).coeff i=0 := by
  have he := z.exactR i hi hj
  rw [a.octic.sq_coeff] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ a.live)

end MF01.LastGate.ContactLift.Ends.Twins
