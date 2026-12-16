import NLA.MF01.TwinsTransport

/-! The same global remainder occurs in both congruences. All error
terms beyond the transported cubic are divisible by the fifth power. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}


namespace Chart
variable (z : Chart r) {I E : V[X]}

lemma relation : c.S^2-g.L*g.R=C f.d*(f.A+C f.u*g.H) := by
  have he := g.eqn
  rw [f.value,map_mul] at he
  linear_combination f.upper+he

lemma physicalL (he : z.G=c.B*I+E) :
    ∃ Y : V[X], r.lower.P∣E+C z.v*g.H-C (z.t^3)*(z.liftL*g.R)-C (z.t^5)*Y := by
  have hb := r.lower.product
  have hu := r.lower.sqP
  simp only [z.lower] at hb hu
  have hx := transfer_eq f.hd (relation (g:=g)) r.upper.sqP r.upper.sqQ r.upper.product
  refine transfer_cut (K:=r.upper.K) (I:=I) (F:=r.upper.P*r.upper.D+2*r.upper.Q*r.upper.K)
    z.upper hb hu ?_ z.localL
  rw [← he,G,v,map_mul,← hx];ring

lemma physicalR (he : z.G=c.B*I+E) :
    ∃ Y : V[X], r.lower.Q∣E+C z.v*g.H-C (z.t^3)*(z.liftR*g.L)-C (z.t^5)*Y := by
  have hb := r.lower.product
  have hu := r.lower.sqQ
  simp only [z.lower] at hb hu
  rw [mul_comm r.lower.P] at hb
  have hx := transfer_eq f.hd (show c.S^2-g.R*g.L=C f.d*(f.A+C f.u*g.H) by
    rw [mul_comm g.R];exact relation (g:=g)) r.upper.sqQ r.upper.sqP
    (by rw [mul_comm r.upper.Q];exact r.upper.product : c.S-r.upper.Q*r.upper.P=C f.d*r.upper.K)
  refine transfer_cut (K:=r.upper.K) (I:=I) (F:=r.upper.Q*r.upper.T+2*r.upper.P*r.upper.K)
    z.upper hb hu ?_ z.localR
  rw [← he,G,v,map_mul,← hx];ring

end Chart

end MF01.LastGate.ContactLift.Ends.Twins
