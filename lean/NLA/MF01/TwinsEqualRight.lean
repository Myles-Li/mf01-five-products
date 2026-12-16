import NLA.MF01.TwinsEqualLeft

/-! The three right readings all vanish at order one. This uses the
actual t-divisibility of the value of the quotient at one. -/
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


lemma EqualFifth.read_right (a : EqualFifth z I s P U b L) (h : Chart.Layer z I Z w) :
    ThreeRows z.t (taylor 1 Z+C w) 0 0 0 := by
  obtain ⟨p,q,k,h1,h2,h3⟩ := (h.low_rows a.divide).2
  let N := taylor 1 r.lower.P*taylor 1 L
  obtain ⟨u,hu⟩ := a.value h
  have hn : N.coeff 0=z.t*((taylor 1 r.lower.P).coeff 0*u) := by
    unfold N;rw [conv_n]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,hu];ring
  have he : π ((z.Q^2).coeff 2)=0 := by
    rw [a.octic.sq_coeff,map_mul,map_pow,a.small,zero_pow (by decide : 8+8-2≠(0:ℕ)),mul_zero]
  have hw (i : ℕ) (hi : i<4) : π (z.W.coeff i)=0 := by
    rw [a.quartic.coeff,map_mul,map_pow,a.small,zero_pow (by omega : 4-i≠0),mul_zero]
  obtain ⟨v,hv⟩ := a.bound
  let e := (P^2).coeff 3*v*s^8
  have hq : (z.Q^2).coeff 3=z.t*e := by
    unfold e;rw [a.octic.sq_coeff,show 8+8-3=5+(8:ℕ) by decide,pow_add,hv];ring
  have hz : π e=0 := by unfold e;rw [map_mul,map_pow,a.small];ring
  let c := (z.Q^2).coeff 2*(taylor 1 g.L).coeff 0-z.W.coeff 2*N.coeff 0+z.t*q
  let d := e*(taylor 1 g.L).coeff 0-z.W.coeff 3*((taylor 1 r.lower.P).coeff 0*u)+
    ((z.Q^2).coeff 2*(taylor 1 g.L).coeff 1-z.W.coeff 2*N.coeff 1)+z.t*k
  refine ⟨p,c,d,h1,?_,?_,?_,?_⟩
  · rw [h2];unfold c N;ring
  · simp only [c,map_add,map_sub,map_mul,z.small,he,hw 2 (by decide)];ring
  · unfold N at hn
    rw [h3,hq,hn];unfold d N;ring
  simp only [d,map_add,map_mul,map_sub,he,hz,z.small,hw 2 (by decide),hw 3 (by decide)]
  ring

end MF01.LastGate.ContactLift.Ends.Twins
