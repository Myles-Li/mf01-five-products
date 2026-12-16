import NLA.MF01.TwinsResponse

/-! Whenever the left fourth coefficient survives, the right octic
cannot be an exact pure power over the original ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}


def Flexible (z : Chart r) (I : V[X]) : Prop :=
  ∀ {δ : V} {x y : ResidueField V}, AtOrder δ (z.t^2) x →
    AtOrder δ ((z.Q^2).coeff 6) y → Response z I δ (x*((z.P.map π)^2).coeff 4) y

lemma Measured.flexible [CharP (ResidueField V) 13]
    (h : Measured z H j I Z Q w) (hH : H=0) : Flexible z I := by
  obtain ⟨μ,u,k,b,L,s⟩ := h.joint_scale hH
  intro δ x y ht h6
  exact (s.high h.full).respond ht h6

lemma Flexible.square (h : Flexible z I)
    (hy : AtOrder (z.t^2) ((z.Q^2).coeff 6) y) :
    Response z I (z.t^2) (((z.P.map π)^2).coeff 4) y := by
  have he := h (x:=1) ⟨1,(mul_one _).symm,map_one _⟩ hy
  rwa [one_mul] at he

lemma Flexible.cube (h : Flexible z I)
    (hy : AtOrder (z.t^2) ((z.Q^2).coeff 6) y) :
    AtOrder (z.t^3) ((z.Q^2).coeff 7) (3*y-2*((z.P.map π)^2).coeff 4) := by
  rw [show z.t^3=z.t*z.t^2 by ring]
  exact (h.square hy).right7

lemma Flexible.rigid [CharP (ResidueField V) 13] (h : Flexible z I)
    (h4 : ((z.P.map π)^2).coeff 4≠0)
    (h6 : AtOrder (z.t^2) ((z.Q^2).coeff 6) 0)
    (h7 : AtOrder (z.t^3) ((z.Q^2).coeff 7) 0) : False := by
  have he := (h.cube h6).unique h7 (pow_ne_zero _ z.live)
  rw [mul_zero,zero_sub,neg_eq_zero] at he
  exact mul_ne_zero two_unit13 h4 he

lemma Flexible.not_pure [CharP (ResidueField V) 13] (h : Flexible z I)
    (h4 : ((z.P.map π)^2).coeff 4≠0) : z.Q≠X^8 := by
  intro he
  apply h.rigid h4
  · exact ⟨0,by rw [he,← pow_mul,coeff_X_pow,if_neg (by decide),mul_zero],map_zero _⟩
  exact ⟨0,by rw [he,← pow_mul,coeff_X_pow,if_neg (by decide),mul_zero],map_zero _⟩

end MF01.LastGate.ContactLift.Ends.Twins
