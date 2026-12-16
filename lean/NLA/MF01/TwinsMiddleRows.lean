import NLA.MF01.TwinsLowReading

/-! Read the transmitted middle column in the original coordinates. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}
variable {a β η : V}


lemma Chart.Layer.left_six {α : V} (h : Chart.Layer z I Z w)
    (hl : I=C (z.t^2)*L) (ha : z.a=z.t^2*α) :
    ∃ R : V[X], X^6∣c.B*L+C z.t*Z-(C α*r.upper.T)*g.R-C (z.t^3)*R := by
  have hx := transfer_eq f.hd (Chart.relation (g:=g)) r.upper.sqP r.upper.sqQ r.upper.product
  obtain ⟨hb,hu⟩ := h.upper_exact hl ha
  obtain ⟨E,hE,_⟩ := slice (m:=3) z.small z.fitP.coeff
  let K := C α*(r.upper.P*r.upper.D+2*r.upper.Q*r.upper.K)
  let N := C α*C z.a*r.upper.K^2
  have he : c.B*L+C z.t*Z+C (z.t*w)*g.H=
      C α*r.upper.T*g.R+r.upper.P*K+C (z.t^10)*N := by
    rw [hb,← hu]
    unfold K N
    simp only [z.upper,map_mul,map_pow] at hx ⊢
    linear_combination C α*hx
  refine ⟨E*K+C (z.t^7)*N,?_⟩
  convert dvd_sub (dvd_mul_of_dvd_left hE K) (dvd_mul_of_dvd_right
    ((pow_dvd_pow _ (by decide : 6≤12)).trans g.left) (C (z.t*w))) using 1
  simp only [map_pow] at he ⊢
  linear_combination he

lemma Chart.Layer.low_rows (h : Chart.Layer z I Z w) (hl : I=C (z.t^2)*L) :
    LowReading z.t Z (z.P^2) z.U g.R (r.lower.Q*L) ∧
    LowReading z.t (taylor 1 Z+C w) (z.Q^2) z.W (taylor 1 g.L)
      (taylor 1 r.lower.P*taylor 1 L) := by
  obtain ⟨α,ha,_⟩ := h.divide_upper hl
  have hb : c.B-r.lower.P*r.lower.Q=C (z.t^5)*(C z.b*r.lower.K) := by
    simp only [r.lower.product,z.lower,map_mul];ring
  constructor
  · obtain ⟨R,hR⟩ := h.left_six hl ha
    have he : C z.a*r.upper.T=C (z.t^2)*(C α*r.upper.T) := by rw [ha,map_mul,mul_assoc]
    exact product_read z.live z.fitU (z.highL.four_low he) hR hb
  obtain ⟨R,hR⟩ := h.right_six hl ha
  have he : taylor 1 (C z.a*r.upper.D)=C (z.t^2)*taylor 1 (C α*r.upper.D) := by
    rw [ha,map_mul C,mul_assoc,taylor_mul,taylor_C]
  have hy := congrArg (taylor (1:V)) hb
  rw [map_sub,taylor_mul,mul_comm (taylor 1 r.lower.P),taylor_mul,taylor_C] at hy
  exact product_read z.live z.fitW (z.highR.four_low he) hR hy

end MF01.LastGate.ContactLift.Ends.Twins
