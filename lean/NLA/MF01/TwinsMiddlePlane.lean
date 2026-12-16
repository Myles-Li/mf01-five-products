import NLA.MF01.TwinsFunctionals

/-! Read the middle column without a bound on the right cubic. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V} {x y u v : V}


variable [CharP (ResidueField V) 13]

lemma Silent.seventh_short (h : Silent z H j I Z Q w) (hH : H=0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) : AtOrder z.t (c.B.coeff 7+4) 0 := by
  obtain ⟨hu,hw⟩ := h.even_cubics hH h4
  refine ⟨z.U.coeff 3+z.W.coeff 3+z.t^4*(z.b*r.lower.K.coeff 7),?_,?_⟩
  · rw [z.seventh_exact];ring
  simp [map_add,map_mul,map_pow,hu,hw,z.small]

theorem SixInput.middle_plane (a : SixInput z b) (h : Silent z H j I Z Q w) (hH : H=0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) :
    AtOrder z.t (phiRow (project c.B Z)) 0 ∧
    AtOrder z.t (psiRow (project c.B Z)) (8*b^7) := by
  obtain ⟨⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩,⟨k,hk,hk'⟩⟩ := a.left_jet h hH h4
  obtain ⟨⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩ := h.right_short hH h4
  obtain ⟨l,hl,hl'⟩ := h.seventh_short hH h4
  obtain ⟨hφ,hψ⟩ := plane_sums c.B h.full.degree
  rw [hφ,hψ,hu,hv,hk,hp,hq,hl]
  constructor
  · refine ⟨u+k-p+2*q-2*l*Z.coeff 4,by ring,?_⟩
    simp [hu',hk',hp',hq',hl']
  refine ⟨3*u+4*v+3*k-3*p+2*q,by ring,?_⟩
  simp only [map_add,map_sub,map_mul,map_ofNat,hu',hv',hk',hp',hq']
  ring

end MF01.LastGate.ContactLift.Ends.Twins
