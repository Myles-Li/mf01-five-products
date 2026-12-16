import NLA.MF01.TwinsFirstSlopes

/-! One odd identity for the two octics, before any assumption on their
centers. This also applies when the residual characteristic occurs at
an earlier valuation than the common scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {x y u v : V}

noncomputable def oddOffset {F : Type*} [Field F] (H : F) (P U : F[X]) :=
    -20*(P^2).coeff 4+45*H*(U.coeff 3)^2

variable [CharP (ResidueField V) 13]

theorem Measured.response_sum (h : Measured z H 0 I Z Q w) :
    AtOrder z.t (oddResponse z.P z.U+oddResponse z.Q z.W)
      (oddOffset H (z.Q.map π) (z.W.map π)-oddOffset H (z.P.map π) (z.U.map π)) := by
  obtain ⟨x,y,u,v,e⟩ := h.endpoints
  obtain ⟨⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩ := (h.first_contact e).responses h e
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩,_,_,⟨k,hk,hk'⟩⟩ := h.derivatives e
  obtain ⟨hy,hv⟩ := h.values5 e
  have hm : (z.U.map π).coeff 3*π v=(z.W.map π).coeff 3*π y := by
    apply mul_left_cancel₀ two_unit13
    linear_combination (z.U.map π).coeff 3*hv-(z.W.map π).coeff 3*hy
  refine ⟨p+q+k-z.U.coeff 3*a-z.W.coeff 3*b,?_,?_⟩
  · linear_combination hp+hq+hk-z.U.coeff 3*ha-z.W.coeff 3*hb
  simp only [map_sub,map_add,map_mul,hp',hq',hk',ha',hb',← coeff_map,fifthDrift,oddOffset,
    e.left.fourth,e.right.fourth,e.left.fifth,e.right.fifth]
  linear_combination 15*(z.W.map π).coeff 3*hv-15*(z.U.map π).coeff 3*hy+hm

omit [CharP (ResidueField V) 13] in
lemma FirstContact.square_third (a : FirstContact z I Z Q w x y u v)
    (h : Measured z H j I Z Q w) (e : Both z H I x y u v) :
    AtOrder z.t ((taylor 1 Q).coeff 3-z.h*oddResponse z.Q z.W)
      (28*H*((z.Q.map π)^2).coeff 4-12*H^2*(z.W.map π).coeff 2-
        48*H^2*((z.W.map π).coeff 3)^2) := by
  obtain ⟨p,hp,hp'⟩ := a.square
  obtain ⟨q,hq,hq'⟩ := (a.responses h e).2
  have hd := h.derivatives e
  obtain ⟨b,hb,hb'⟩ := hd.right
  obtain ⟨hy,hv⟩ := h.values5 e
  refine ⟨p-z.h*q+(2*v+z.h*z.W.coeff 3)*b,?_,?_⟩
  · linear_combination hp-z.h*hq+(2*v+z.h*z.W.coeff 3)*hb
  simp only [map_add,map_sub,map_mul,map_ofNat,hp',hq',hb',h.toInitial.top,hd.high]
  simp only [← coeff_map]
  simp only [thirdDrift,fifthDrift,e.right.fifth,e.right.fourth]
  linear_combination (z.W.map π).coeff 3*H*hy+
    (π y+2*π v-18*H*(z.W.map π).coeff 3)*hv

end MF01.LastGate.ContactLift.Ends.Twins
