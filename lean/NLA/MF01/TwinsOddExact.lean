import NLA.MF01.TwinsFifthBoth

/-! Eliminate both odd contributions in the corrected equation. The pivot
is a unit even in the presence of arbitrary ramification. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable [CharP (ResidueField V) 13]

lemma isolate_fifth {t r y c h D a b n m e f : V} {A : ResidueField V}
    (hD : π D≠0) (hc : π c=0) (hh : π h=0)
    (hr : 4*D*r= -a*e+b*f) (hy : 2*D*y=n*e+m*f)
    (hf : AtOrder t f 0) (hw : AtOrder t (2*e-3*r*h-c*y) (-6*A)) :
    AtOrder t e (-3*A) := by
  have he : (8*D+3*h*a-2*c*n)*e=4*D*(2*e-3*r*h-c*y)+(3*h*b+2*c*m)*f := by
    linear_combination 3*h*hr+2*c*hy
  apply AtOrder.solve_linear _ he hw hf
  · simp only [map_sub,map_add,map_mul,map_ofNat,hh,hc];ring
  simp only [map_sub,map_add,map_mul,map_ofNat,hh,hc,mul_zero,zero_mul,add_zero,sub_zero]
  rw [show (8:ResidueField V)=2^3 by norm_num]
  exact mul_ne_zero (pow_ne_zero _ two_unit13) hD

variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}

theorem Silent.odd_exact (h : Silent z H j I Z Q w) (hH : H=0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) :
    AtOrder z.t ((z.P^2).coeff 5) (-3*((z.P.map π)^2).coeff 4) ∧
    AtOrder z.t ((z.U^2-z.P).coeff 3) (5*z.leftTwo) ∧
    AtOrder z.t ((z.P^2).coeff 7) 0 := by
  obtain ⟨_,_,b,d,hd,hb,hr⟩ := h.even_form hH h4
  obtain ⟨hD,hE⟩ := hr.even_relation hd hb
  have h9 := z.exactL 9 (by decide) (by decide)
  have h11 := z.exactL 11 (by decide) (by decide)
  obtain ⟨e5,e7⟩ := odd_system z.fitP.degree z.fitP.top h9 h11
  have hj := odd_lower (unit_two V (by decide : 2<13)) z.fitP.degree z.fitP.top h11
    z.fitU.degree z.fitU.top z.stepL
  obtain ⟨h3,hu⟩ := odd_cubic z.fitP.degree z.fitP.top h9 h11
    z.fitU.degree z.fitU.top z.stepL
  have he : π (oddDet z.P)=oddDet (z.P.map π) := by
    simp only [oddDet,odd55,odd57,odd75,odd77,map_mul,map_pow,map_add,map_sub,map_ofNat,coeff_map]
  have hn : π (oddNum z.P z.U)=oddNum (z.P.map π) (z.U.map π) := by
    simp only [oddNum,oddJ5,oddJ7,odd77,odd75,map_mul,map_pow,map_add,map_sub,map_ofNat,coeff_map]
  have hh := h.nextL
  rw [hH,zero_mul] at hh
  have h7 : AtOrder z.t ((z.P^2).coeff 7) 0 := hh
  obtain ⟨k,hk,hy⟩ := h.fifth_left hH h4
  have h5 := isolate_fifth (he.trans_ne hD) hk (h.toInitial.top.trans hH)
    (cubic_identity e5 e7 h3 hu).2 (odd_identity e5 e7 hj) h7 hy
  refine ⟨h5,AtOrder.solve_linear ?_ (odd_identity e5 e7 hj) h5 h7 ?_,h7⟩
  · rw [map_mul,map_ofNat,he];exact mul_ne_zero two_unit13 hD
  rw [map_mul,map_ofNat,he,hn];exact hE

end MF01.LastGate.ContactLift.Ends.Twins
