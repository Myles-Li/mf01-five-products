import NLA.MF01.TwinsEvenColumns

/-! Contradiction at equal scale with the first even input.
Only two rows of the three-column test are used. -/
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


lemma EqualFifth.square_projection (a : EqualFifth z I s P U b L)
    (h : Depth z H j I Z Q w) (i : Row) :
    project c.B Q i=z.t^3*project c.B (L^2) i := by
  have he := h.full.projectQ i
  rw [h.full.project_final h.square,a.divide,mul_pow,← map_pow,Quarter.project_scale] at he
  apply mul_left_cancel₀ (pow_ne_zero 21 z.live)
  linear_combination he

variable [CharP (ResidueField V) 13]

theorem EqualFifth.false (a : EqualFifth z I s P U b L)
    (h : Depth z H j I Z Q w) (h4 : ((z.P.map π)^2).coeff 4≠0)
    (ht : z.leftTwo≠0) : False := by
  obtain ⟨D,hD,hd⟩ := a.first
  have hf (i : Row) : project c.B z.J i=z.t*project c.B D i := by
    rw [hD,Quarter.project_scale]
  obtain ⟨h6,h5⟩ := even_first_rows (c.B.map π) hd
  obtain ⟨q6,q5⟩ := even_square_rows f.octic a.leading
  obtain ⟨e6,et⟩ := middle_two (B:=c.B) z.small h.full.degree (a.read_left h.full)
    (a.read_right h.full)
  have hx : 11*b^6≠0 := a.input.even_six.2.2.1.symm.trans_ne h4
  have hy : 6*b^3≠0 := a.input.even_six.2.2.2.symm.trans_ne ht
  refine two_test z.live z.small h.common hf ?_ ?_ e6
    (mul_ne_zero (neg_ne_zero.mpr two_unit13) (pow_ne_zero _ a.liveB)) et
    (pow_ne_zero _ a.liveB) (a.square_projection h) ?_ ?_
  · rw [Quarter.project_map,h6]
  · rw [testRow,map_add,map_mul,Quarter.project_map,Quarter.project_map,h6,h5,mul_zero,add_zero]
    exact neg_ne_zero.mpr hy
  · rw [Quarter.project_map,Polynomial.map_pow,q6,zero_sub]
    exact mul_ne_zero (mul_ne_zero two_unit13 (neg_ne_zero.mpr hx)) hx
  rw [testRow,map_add,map_mul,map_ofNat,Quarter.project_map,Quarter.project_map,
    Polynomial.map_pow,q6,q5];ring

end MF01.LastGate.ContactLift.Ends.Twins
