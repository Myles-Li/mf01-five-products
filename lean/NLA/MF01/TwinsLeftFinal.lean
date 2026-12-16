import NLA.MF01.TwinsLowBoth

/-! The left slope and all three low readings for the nonzero quadratic,
including the regime where the quotient is earlier than t squared. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V} {x y u v : V}


variable [CharP (ResidueField V) 13]

lemma SixInput.slope (a : SixInput z b) (h : Measured z H j I Z Q w) (hH : H=0)
    (e : Both z H I x y u v) :
    AtOrder z.t y (-2*(11*b^6)) := by
  obtain ⟨r,hr,hr'⟩ := (h.read_left hH e).five
  obtain ⟨k,hk,hk'⟩ := a.five
  obtain ⟨d,hd,_⟩ := a.cubics.2
  have hi := e.left.second.trans hH
  rw [hk,hd] at hr
  refine ⟨k-d*I.coeff 2-r,by linear_combination -hr,?_⟩
  rw [map_sub,map_sub,map_mul,hi,mul_zero,hk',hr',a.input.even_six.2.2.1]
  linear_combination -11*b^6*(Outer.thirteen (R:=ResidueField V))

theorem SixInput.left_jet (a : SixInput z b) (h : Silent z H j I Z Q w) (hH : H=0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) :
    shortThree z.t Z (2*b^7) ∧ AtOrder z.t (Z.coeff 3) 0 := by
  obtain ⟨x,y,u,v,e⟩ := h.endpoints
  obtain ⟨h12,r,hr,hr'⟩ := a.reading h hH h4 e
  obtain ⟨k,hk,hk'⟩ := a.slope h.toMeasured hH e
  obtain ⟨⟨c,hc,hc'⟩,⟨d,hd,hd'⟩⟩ := a.cubics
  obtain ⟨m,hm⟩ := a.first_odd
  have hi := e.left.second.trans hH
  have hx := (e.late h.toLate hH).2.2.2.trans a.input.even_six.2.2.1
  have hu := a.input.cubic_six.2.2.2
  rw [coeff_map] at hu
  rw [hk,hc,hd,hm] at hr
  refine ⟨h12,r+c-d*x-z.U.coeff 2*k-m*I.coeff 2,by linear_combination hr,?_⟩
  simp only [map_add,map_sub,map_mul,hr',hc',hd',hx,hu,hk',hi]
  linear_combination 35*b^7*(Outer.thirteen (R:=ResidueField V))

end MF01.LastGate.ContactLift.Ends.Twins
