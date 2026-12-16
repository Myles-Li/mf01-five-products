import NLA.MF01.TwinsPureQuartic

/-! The four left coefficients of the lower discrepancy at t s⁶. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable [CharP (ResidueField V) 13]

lemma PureInput.lower_cubic (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    AtOrder (z.t*s^6) ((z.U^2-z.P).coeff 3) (10*((π v)^2*d^2)) := by
  have he := odd_lower (unit_two V (by decide : 2<13)) z.fitP.degree z.fitP.top
    (z.exactL 11 (by decide) (by decide)) z.fitU.degree z.fitU.top z.stepL
  obtain ⟨x,hx,hx'⟩ := a.odd.1
  obtain ⟨y,hy,hy'⟩ := a.seven_fine n
  obtain ⟨c,hc,hc'⟩ := (a.even n).1
  obtain ⟨l,hl,hl'⟩ := (a.quartic n).2.1
  obtain ⟨_,h4,_,_,hu,h0⟩ := a.base
  rw [oddJ5,hl,hc,hx,hy] at he
  refine ⟨(l+c)*x+oddJ7 z.P z.U*y,by linear_combination he,?_⟩
  simp only [oddJ7,map_add,map_mul,map_sub,map_pow,h0,hu,h4,hx',hy',hc',hl']
  linear_combination 15*(π v)^2*d^2*(Outer.thirteen (R:=ResidueField V))

lemma PureInput.lower_low (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    π ((z.U^2-z.P).coeff 0)=d^2 ∧
    AtOrder z.t ((z.U^2-z.P).coeff 1) (11*d^2) ∧
    AtOrder (s^6) ((z.U^2-z.P).coeff 2) (9*((π v)^2*d^2)) := by
  obtain ⟨_,_,_,h0,_,hu⟩ := a.base
  obtain ⟨x,hx,hx'⟩ := a.odd.2.2.2
  obtain ⟨y,hy,hy'⟩ := (a.even n).2
  obtain ⟨_,⟨b,hb,hb'⟩,⟨e,he,he'⟩⟩ := a.quartic n
  have ht : z.t^2=s^6*v^2 := by rw [n.balance.cube];ring
  simp only [coeff_sub,sq z.U,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,
    zero_add,hx,hy,hb,he]
  refine ⟨?_,⟨2*z.U.coeff 0*e-x,by ring,?_⟩,⟨2*z.U.coeff 0*b+v^2*e^2-y,?_,?_⟩⟩
  · rw [map_sub,map_mul,h0,hu]
    linear_combination 6*d^2*(Outer.thirteen (R:=ResidueField V))
  · rw [map_sub,map_mul,map_mul,map_ofNat,hu,he',hx']
    linear_combination 3*d^2*(Outer.thirteen (R:=ResidueField V))
  · linear_combination e^2*ht
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hu,hb',he',hy']
  linear_combination (π v)^2*d^2*(Outer.thirteen (R:=ResidueField V))

def LowJet (δ t : V) (D : V[X]) (i : ℕ) (x : ResidueField V) : Prop :=
  AtOrder δ (D.coeff i*t^(3-i)) x

theorem PureInput.left_fine (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    let L := (π v)^2*d^2
    let jet := LowJet (z.t*s^6) z.t (z.U^2-z.P)
    jet 0 L ∧ jet 1 (11*L) ∧ jet 2 (9*L) ∧ jet 3 (10*L) := by
  obtain ⟨hc,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := a.lower_low n
  have ht : z.t^2=s^6*v^2 := by rw [n.balance.cube];ring
  simp only [LowJet,Nat.reduceSub,pow_zero,pow_one,mul_one]
  refine ⟨⟨v^2*(z.U^2-z.P).coeff 0,?_,?_⟩,⟨v^2*x,?_,?_⟩,
    ⟨y,by rw [hy];ring,hy'⟩,a.lower_cubic n⟩
  · linear_combination z.t*(z.U^2-z.P).coeff 0*ht
  · rw [map_mul,map_pow,hc]
  · rw [hx];linear_combination z.t*x*ht
  rw [map_mul,map_pow,hx'];ring

end MF01.LastGate.ContactLift.Ends.Twins
