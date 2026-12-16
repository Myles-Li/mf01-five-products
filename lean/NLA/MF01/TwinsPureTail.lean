import NLA.MF01.TwinsPureDivision

/-! All terms lost in the high triangular solve have zero residue after
the indicated divisions. This includes the leading zero of the cubic. -/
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

lemma PureInput.third_fine (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    AtOrder (z.t*s^6) (z.P.coeff 3) (2*(π v)^2*d^2) := by
  have he := (pure_odd_rows z.fitP.degree z.fitP.top (z.exactL 9 (by decide) (by decide))
    (z.exactL 11 (by decide) (by decide))).1
  obtain ⟨x,hx,hx'⟩ := a.odd.1
  obtain ⟨y,hy,hy'⟩ := (a.even n).1
  obtain ⟨u,hu,hu'⟩ := a.seven_fine n
  rw [hx,hy,hu] at he
  refine AtOrder.scalar (a:=2) (y:= -2*(x*y+z.P.coeff 4*u)) ?_ ?_ ?_
  · rw [map_ofNat];exact two_unit13
  · linear_combination he
  simp only [map_mul,map_add,map_neg,map_ofNat,hx',hy',hu',a.base.2.1]
  linear_combination -14*(π v)^2*d^2*(Outer.thirteen (R:=ResidueField V))

lemma PureInput.tail (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    let T := shortQuot z.P z.U
    π (T.coeff 0)=8*d^3 ∧ AtOrder z.t (T.coeff 1) (2*d^3) ∧
    AtOrder (s^6) (T.coeff 2) (3*(π v)^2*d^3) ∧
    AtOrder (z.t*s^6) (T.coeff 3) (3*(π v)^2*d^3) := by
  obtain ⟨hm,hn⟩ := stretch_monic z.fitU
  obtain ⟨e3,e2,e1,e0⟩ := short_high z.P hm hn
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := a.high n
  obtain ⟨u,hu,hu'⟩ := a.five
  obtain ⟨⟨c,hc,_⟩,⟨b,hb,_⟩,⟨k,hk,_⟩⟩ := a.quartic n
  have h4 := a.input.even_zero.2.2.1
  have hp := Outer.thirteen (R:=ResidueField V)
  rw [h4] at hu'
  rw [hy] at e3
  rw [hx,hc,e3] at e2
  rw [hu,hc,hb,e3] at e1
  rw [hc,hb,hk] at e0
  refine ⟨?_,?_,?_,⟨y,e3,by rw [hy'];linear_combination (π v)^2*d^3*hp⟩⟩
  · rw [e0,map_sub,map_sub,map_sub,← coeff_map,Polynomial.map_pow,h4]
    simp [n.small,z.small]
  · refine ⟨u-s^6*c*(shortQuot z.P z.U).coeff 2-s^12*b*y,by linear_combination e1,?_⟩
    simp only [map_sub,map_mul,map_pow,n.small,hu']
    linear_combination -2*d^3*hp
  refine ⟨x-z.t^2*s^6*c*y,by linear_combination e2,?_⟩
  simp only [map_sub,map_mul,map_pow,n.small,hx']
  linear_combination (π v)^2*d^3*hp

end MF01.LastGate.ContactLift.Ends.Twins
