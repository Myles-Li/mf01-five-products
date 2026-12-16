import NLA.MF01.TwinsResponseSum

/-! The first variation of the square column is determined by the two
transverse readings and a single odd response at the right. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {x y u v : V}

noncomputable def squareReading {F : Type*} [Field F] (H : F) (P U : F[X]) :=
    10*H*highEntry H P U

noncomputable def squareShift {F : Type*} [Field F] (H : F) (P U : F[X]) :=
    28*H*(P^2).coeff 4-12*H^2*U.coeff 2-48*H^2*(U.coeff 3)^2-2*squareReading H P U

variable [CharP (ResidueField V) 13]

lemma Measured.square_two {L R : V[X]} (h : Measured z H j I Z Q w)
    (e : Both z H I x y u v)
    (hL : L.map π=squareJet H (π x) (π y) (z.U.map π))
    (hR : R.map π=squareJet H (π u) (π v) (z.W.map π)) :
    π (L.coeff 2)=squareReading H (z.P.map π) (z.U.map π) ∧
    π (R.coeff 2)=squareReading H (z.Q.map π) (z.W.map π) := by
  have hl := h.highL
  have hr := h.highR
  rw [Chart.l,← coeff_map,Polynomial.map_pow] at hl
  rw [Chart.q,← coeff_map,Polynomial.map_pow] at hr
  have h40 (a : ResidueField V) : a=10*(4*a) := by
    linear_combination -3*a*(Outer.thirteen (R:=ResidueField V))
  rw [← coeff_map,← coeff_map,hL,hR,squareReading,squareReading,mul_assoc,mul_assoc 10 H,
    ← e.left.entry hl,← e.right.entry hr]
  exact ⟨h40 _,h40 _⟩

theorem Measured.square_lead (h : Measured z H 0 I Z Q w) :
    AtOrder z.t (Q.coeff 6-z.h*oddResponse z.Q z.W)
      (squareReading H (z.P.map π) (z.U.map π)-squareReading H (z.Q.map π) (z.W.map π)+
        squareShift H (z.Q.map π) (z.W.map π)) := by
  obtain ⟨x,y,u,v,e⟩ := h.endpoints
  obtain ⟨L,R,a,hL,hR⟩ := h.square_jets e
  obtain ⟨hl,hr⟩ := h.square_two e hL hR
  obtain ⟨p,hp,hp'⟩ := a.lead h.square_degree z.small
  obtain ⟨q,hq,hq'⟩ := (h.first_contact e).square_third h e
  refine ⟨p+q,by linear_combination hp+hq,?_⟩
  rw [map_add,hp',hq',hl,hr,squareShift];ring

end MF01.LastGate.ContactLift.Ends.Twins
