import NLA.MF01.TwinsRamified

/-! The first-order test for the two normalized columns. This
lemma rules out the simultaneous first-order readings; it does not
assume that either reading has already been derived. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}


lemma LineData.square_projection {a : ResidueField V} (d : LineData z I w L a)
    (h : Depth z H j I Z Q w) (i : Row) :
    project c.B Q i=z.t^3*project c.B (L^2) i := by
  have he := h.full.projectQ i
  rw [h.full.project_final h.square,d.divide,mul_pow,← map_pow,Quarter.project_scale] at he
  apply mul_left_cancel₀ (pow_ne_zero 21 z.live)
  linear_combination he

noncomputable def testRow (A : Row → V) := A .fifth+4*A .sixth

structure Reading (t : V) (A : Row → V) (b d : ResidueField V) : Prop where
  base : π (A .sixth)=b
  correction : ∃ r, testRow A=t*r ∧ π r=d

lemma equal_cross {A B D : Row → V} {s t : V} {a b c d : ResidueField V}
    (ht : t≠0) (ht0 : π t=0) (ha : Reading t A a b) (hb : Reading t B c d)
    (he : ∀ i, B i=2*s*A i-t^3*s^2*D i) : d*a=b*c := by
  obtain ⟨u,hu,hu'⟩ := ha.correction
  obtain ⟨v,hv,hv'⟩ := hb.correction
  have hw : v=2*s*u-t^2*s^2*testRow D := by
    apply mul_left_cancel₀ ht
    unfold testRow at hu hv ⊢
    linear_combination he .fifth+4*he .sixth-hv+2*s*hu
  have hs := he .sixth
  rw [← hv',← hu',← ha.base,← hb.base,hw,hs]
  simp only [map_sub,map_mul,map_pow,ht0,zero_pow (by decide : (2:ℕ)≠0),
    zero_pow (by decide : (3:ℕ)≠0),zero_mul,sub_zero]
  ring

lemma Single.avoid [CharP (ResidueField V) 13] (a : Single z j I w x L)
    (h : Ramified z H j I Z Q w) (hj : j≠0) (h4 : ((z.P.map π)^2).coeff 4≠0)
    (he : Reading z.t (project c.B Z) (5*x^13) (x^14))
    (hq : Reading z.t (project c.B (L^2)) (11*x^24) (12*x^25)) : False := by
  obtain ⟨s,hs⟩ := h.forced hj (h.live_value hj h4) _ _ (pow_ne_zero 3 z.live)
    (a.data.square_projection h.toDepth)
  have hc := equal_cross (D:=project c.B z.J) z.live z.small he hq hs
  have hn : (49:ResidueField V)≠0 := by
    exact_mod_cast (show ((49:ℕ):ResidueField V)≠0 from fun hz => (by decide : ¬13∣49)
      ((CharP.cast_eq_zero_iff _ 13 49).mp hz))
  apply mul_ne_zero hn (pow_ne_zero 38 a.live)
  linear_combination hc

end MF01.LastGate.ContactLift.Ends.Twins
