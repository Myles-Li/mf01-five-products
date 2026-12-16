import NLA.MF01.TwinsClashGate

/-! Transfer six low coefficients to the actual right block. Keep
the error as a multiple of the cube, including its constant term. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {B L Z M F P U K N D : V[X]} {t w : V}

lemma through_five (ht : π t=0) (hp : Fits t 8 P U)
    (hd : X^6∣D-1)
    (he : B*L+C t*Z+C (t*w)*D=M*F+P*K+C (t^10)*N) :
    ∃ R : V[X], X^6∣B*L+C t*(Z+C w)-M*F-C (t^3)*R := by
  obtain ⟨E,hE,_⟩ := slice (m:=3) ht hp.coeff
  refine ⟨E*K+C (t^7)*N,?_⟩
  convert dvd_sub (dvd_mul_of_dvd_left hE K) (dvd_mul_of_dvd_right hd (C (t*w))) using 1
  simp only [map_mul,map_pow] at he ⊢
  linear_combination he

lemma through_one (ht : π t=0) (hp : Fits t 8 (taylor 1 P) U)
    (hd : (X-1)^14∣D-1)
    (he : B*L+C t*Z+C (t*w)*D=M*F+P*K+C (t^10)*N) :
    ∃ R : V[X], X^6∣(taylor 1 B)*(taylor 1 L)+C t*(taylor 1 Z+C w)-
      taylor 1 M*taylor 1 F-C (t^3)*R := by
  have hh := congrArg (taylor (1:V)) he
  simp only [map_add,taylor_mul,taylor_C] at hh
  have hy := Local.shift.mp ((pow_dvd_pow _ (by decide : 6≤14)).trans hd)
  rw [map_sub,taylor_one] at hy
  exact through_five ht hp hy hh

variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Blocks f} {r : Roots g}

variable {z : Chart r} {I Q : V[X]} {α : V}

lemma Chart.Layer.upper_exact (h : Chart.Layer z I Z w)
    (hl : I=C (z.t^2)*L) (ha : z.a=z.t^2*α) :
    c.B*L+C z.t*Z=C α*f.A ∧ α*f.u=z.t*w := by
  have he := h.quotient
  have hv := h.value
  rw [Chart.G,ha,hl] at he
  rw [Chart.v,ha] at hv
  constructor
  · apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 z.live))
    simp only [map_mul,map_pow] at he ⊢
    linear_combination -he
  apply mul_left_cancel₀ (pow_ne_zero 2 z.live)
  linear_combination hv

lemma Chart.Layer.right_six (h : Chart.Layer z I Z w)
    (hl : I=C (z.t^2)*L) (ha : z.a=z.t^2*α) :
    ∃ R : V[X], X^6∣(taylor 1 c.B)*(taylor 1 L)+C z.t*(taylor 1 Z+C w)-
      taylor 1 (C α*r.upper.D)*taylor 1 g.L-C (z.t^3)*R := by
  have hx := transfer_eq f.hd (show c.S^2-g.R*g.L=C f.d*(f.A+C f.u*g.H) by
    rw [mul_comm g.R];exact Chart.relation (g:=g)) r.upper.sqQ r.upper.sqP
    (by rw [mul_comm r.upper.Q];exact r.upper.product : c.S-r.upper.Q*r.upper.P=C f.d*r.upper.K)
  obtain ⟨hb,hu⟩ := h.upper_exact hl ha
  let K := C α*(r.upper.Q*r.upper.T+2*r.upper.P*r.upper.K)
  let N := C α*C z.a*r.upper.K^2
  have he : c.B*L+C z.t*Z+C (z.t*w)*g.H=
      C α*r.upper.D*g.L+r.upper.Q*K+C (z.t^10)*N := by
    rw [hb,← hu]
    unfold K N
    simp only [z.upper,map_mul,map_pow] at hx ⊢
    linear_combination C α*hx
  exact through_one z.small z.fitQ g.right he

end MF01.LastGate.ContactLift.Ends.Twins
