import NLA.MF01.TwinsCubicSix

/-! Data at the equal fifth scale with a nonzero left quadratic term. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}
variable {b : ResidueField V} {L : V[X]}


structure EqualFifth (z : Chart r) (I : V[X]) (s : V) (P U : V[X]) (b : ResidueField V)
    (L : V[X]) : Prop extends InnerRight z s P U where
  bound : z.t∣s^5
  liveB : b≠0
  input : Read (z.P.map π) (z.U.map π) (four 0 b 0 (6*b^2)) 0 0
  leading : L.map π=(X-1)^2*(C (0-11*b^6)*X^2+C (11*b^6))
  divide : I=C (z.t^2)*L
  left5 : AtOrder z.t ((z.P^2).coeff 5) (-3*(11*b^6))
  left7 : AtOrder z.t ((z.P^2).coeff 7) 0
  first : ∃ D : V[X], z.J=C z.t*D ∧ D.map π= -C (6*b^3)*X^2*(X-1)^3

lemma Coupling.equal_fifth (a : Coupling z I s v m p q P U)
    (he : EvenShapes z) (h : Flexible z I)
    (hp : π p≠0) (ht : z.leftTwo≠0) : ∃ b L, EqualFifth z I s P U b L := by
  obtain ⟨_,b,hb,hr,h4,h2⟩ := he.resolve_left (fun hh => ht hh.1)
  obtain ⟨_,_,hc⟩ := a.alternatives.resolve_left (fun hh => ht hh.2.2)
  obtain ⟨_,hs,_⟩ := hc.resolve_left (fun hh => mul_ne_zero hp ht hh.1)
  obtain ⟨e,he⟩ := ((residue_ne_zero_iff_isUnit _).mp hp).exists_right_inv
  have hh : s^3*m=z.t*e := by rw [a.balance.fifth.1,mul_assoc,he,mul_one]
  have hd : z.t∣s^5 := ⟨e*q,by rw [a.balance.fifth.2,hh,mul_assoc]⟩
  have h6 : AtOrder (z.t^2) ((z.Q^2).coeff 6) 0 := by
    obtain ⟨k,hk⟩ := hd
    refine ⟨k^2*(P^2).coeff 6,?_,?_⟩
    · rw [a.toInnerRight.six,show s^10=(s^5)^2 by ring,hk,mul_pow,mul_assoc]
    rw [map_mul,← coeff_map,Polynomial.map_pow,show ((P.map π)^2).coeff 6=0 from hs,mul_zero]
  have hR := h.square h6
  rw [h4] at hR
  obtain ⟨K,hK,hk⟩ := hR.full
  refine ⟨b,K,a.toInnerRight,hd,hb,hr,hk,hK,?_,?_,?_⟩
  · obtain ⟨d,hd,hd'⟩ := hR.left5
    refine ⟨d,mul_left_cancel₀ z.live ?_,hd'⟩
    rw [hd,pow_two,mul_assoc]
  · obtain ⟨d,hd,_⟩ := hR.left7
    exact ⟨z.t^2*d,by rw [hd,mul_assoc],by rw [map_mul,map_pow,z.small];ring⟩
  obtain ⟨β,hβ,hj⟩ := a.normalized
  refine ⟨C e*(C β*f.J),?_,?_⟩
  · rw [Chart.J,hβ,hh];simp only [map_mul];ring
  have he' : π e*π p=1 := by rw [mul_comm,← map_mul,he,map_one]
  rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,hj,h2]
  rw [← mul_assoc,← mul_assoc,mul_neg,← map_mul,← mul_assoc,he',one_mul]

end MF01.LastGate.ContactLift.Ends.Twins
