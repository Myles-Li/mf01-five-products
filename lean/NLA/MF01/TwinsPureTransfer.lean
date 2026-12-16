import NLA.MF01.TwinsPureLiftL

/-! Both errors in the physical transfer carry the common divisor of
the quotient and the high error. Keep it through scalar cancellation. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom

section
variable {R : Type*} [CommRing R] [IsDomain R]
variable {U W B P D M N K T F I L Z H A : R[X]} {d b a t δ μ k w : R}

lemma fine_transfer (ht : t≠0) (hm : U.Monic) (hd : d=a*t^10)
    (hb : B-U*W=C (b*t^5)*N) (hu : U^2-P=C (b*t^5)*M)
    (he : B*I+C (t^3)*Z+C (t^3*w)*H=C a*(T*D+P*F+C d*K^2))
    (hr : (C a*T)%ₘU=C (t^3)*L)
    (ha : δ∣a) (hi : C δ∣I) (hs : t^2*δ=μ*k) (hl : L=C μ*A) :
    ∃ Y : R[X], U∣Z+C w*H-C μ*(A*D+C k*Y) := by
  obtain ⟨α,hα⟩ := ha
  obtain ⟨G,hG⟩ := hi
  let Y := C α*C a*C (t^5)*K^2-C b*M*C α*F-C b*N*G
  have hh := modByMonic_add_div (C a*T) U
  rw [hr,hl] at hh
  have h5 : t^5*δ=t^3*(μ*k) := by rw [← hs];ring
  refine ⟨Y,cancel_scalar (pow_ne_zero 3 ht) hm ?_⟩
  refine ⟨(C a*T/ₘU)*D+U*C a*F-W*I,?_⟩
  have hk := congrArg (C : R →+* R[X]) h5
  rw [hd] at he
  unfold Y
  simp only [hG,hα,map_mul,map_pow] at he hh hb hu hk ⊢
  linear_combination he-D*hh-C δ*C α*F*hu-C δ*G*hb+
    (C α*(C δ*C α)*C t^5*K^2-C b*M*C α*F-C b*N*G)*hk

end
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

theorem Chart.Layer.fine_cuts {D E : V[X]} (h : Chart.Layer z I Z w)
    (n : Rezoom z I s v m p q P U)
    (hl : z.liftL=C (s^9*m^2)*D) (hr : z.liftR=C (s^9*m^2)*E) :
    ∃ A B : V[X],
      r.lower.P∣Z+C w*g.H-C (s^9*m^2)*(D*g.R+C (s^3*v^2)*A) ∧
      r.lower.Q∣Z+C w*g.H-C (s^9*m^2)*(E*g.L+C (s^3*v^2)*B) := by
  obtain ⟨L,hL,_⟩ := n.data.full
  have hb := r.lower.product
  have hu := r.lower.sqP
  have hv := r.lower.sqQ
  simp only [z.lower] at hb hu hv
  have hl' := transfer_eq f.hd (Chart.relation (g:=g)) r.upper.sqP r.upper.sqQ r.upper.product
  have hr' := transfer_eq f.hd (show c.S^2-g.R*g.L=C f.d*(f.A+C f.u*g.H) by
    rw [mul_comm g.R];exact Chart.relation (g:=g)) r.upper.sqQ r.upper.sqP
    (by rw [mul_comm r.upper.Q];exact r.upper.product : c.S-r.upper.Q*r.upper.P=C f.d*r.upper.K)
  have h1 := fine_transfer (K:=r.upper.K) (I:=I) (Z:=Z) (w:=w) (H:=g.H) (D:=g.R)
    (F:=r.upper.P*r.upper.D+2*r.upper.Q*r.upper.K)
    z.live r.lower.monicP z.upper hb hu (by
      rw [← h.quotient,← h.value,Chart.G,Chart.v,map_mul,← hl'];ring)
    z.localL n.data.upper ⟨L,hL⟩ n.balance.scales.2.2.1 hl
  rw [mul_comm r.lower.P] at hb
  have h2 := fine_transfer (K:=r.upper.K) (I:=I) (Z:=Z) (w:=w) (H:=g.H) (D:=g.L)
    (F:=r.upper.Q*r.upper.T+2*r.upper.P*r.upper.K)
    z.live r.lower.monicQ z.upper hb hv (by
      rw [← h.quotient,← h.value,Chart.G,Chart.v,map_mul,← hr'];ring)
    z.localR n.data.upper ⟨L,hL⟩ n.balance.scales.2.2.1 hr
  obtain ⟨A,hA⟩ := h1
  obtain ⟨B,hB⟩ := h2
  exact ⟨A,B,hA,hB⟩

end MF01.LastGate.ContactLift.Ends.Twins
