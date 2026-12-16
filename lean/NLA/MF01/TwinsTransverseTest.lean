import NLA.MF01.TwinsSquareJets

/-! The two transverse rows of the projective equations. If the first
row of each outside column survives, the second middle row must vanish.
This argument holds for any three columns with the same bounds. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

lemma Common.transverse_test [CharP (ResidueField V) 13]
    {A E Q : Row → V} {l t : V} {x y : ResidueField V}
    (h : Common A E Q 1 1) (ht : t≠0) (hs : π t=0)
    (ha : AtOrder t (tilt l A .fifth) x) (hb : t^2∣transverse l A)
    (hq : AtOrder t (tilt l Q .fifth) y) (hr : t^2∣transverse l Q) :
    x=0 ∨ y=0 ∨ π (transverse l E)=0 := by
  let f (i : Row) := (⟨tilt l A i,tilt l E i,tilt l Q i⟩ : Quad V)
  let g := (⟨transverse l A,transverse l E,transverse l Q⟩ : Quad V)
  obtain ⟨u,v,hn,he⟩ := h
  have h5 : (f .fifth).atPair u v=0 := by
    simp only [f,Quad.atPair,tilt]
    linear_combination he .fifth-3*l*he .sixth
  have h3 : g.atPair u v=0 := by
    simp only [g,Quad.atPair,transverse,tilt]
    linear_combination he .skew+6*he .fifth+(10*l^3-18*l)*he .sixth
  obtain ⟨a,ha,ha'⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc,hc'⟩ := hq
  obtain ⟨d,hd⟩ := hr
  have hz := resultant_zero hn h5 h3
  simp only [resultant2,f,g,ha,hb,hc,hd] at hz
  have hh : t^4*(a*d-c*b)^2-
      4*(a*transverse l E-t*tilt l E .fifth*b)*(t*tilt l E .fifth*d-c*transverse l E)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination hz
  have hi := congrArg π hh
  simp only [map_sub,map_mul,map_pow,map_zero,map_ofNat,hs,ha',hc',
    zero_pow (by decide : (4:ℕ)≠0),zero_mul,sub_zero,zero_sub,neg_eq_zero] at hi
  have h4 : (4:ResidueField V)≠0 := by
    rw [show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  by_contra! hv
  exact mul_ne_zero (mul_ne_zero h4 (mul_ne_zero hv.1 hv.2.2))
    (neg_ne_zero.mpr (mul_ne_zero hv.2.1 hv.2.2)) hi

variable {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}

lemma Chart.Layer.middle_transverse (h : Chart.Layer z I Z w) {l : V} (hl : π l= -1) :
    π (transverse l (project c.B Z))=4*π w := by
  obtain ⟨_,hf,hs⟩ := border_rows f.octic h.image (natDegree_map_le.trans h.degree) h.row
  simp only [transverse,tilt,map_add,map_sub,map_mul,map_pow,map_ofNat,Quarter.project_map,hl]
  linear_combination hs+6*hf

end MF01.LastGate.ContactLift.Ends.Twins
