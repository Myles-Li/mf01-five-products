import NLA.MF01.TwinsThreeTop

/-! The visible late quartic has a single remaining leading
scalar. No comparison between the valuations of t and thirteen. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


variable {l m b e d : V} {T : V[X]}

structure ReducedTop (z : Chart r) (I : V[X]) (w : V) (l m : V) (T : V[X])
    (b e d g₀ r₀ : V) : Prop extends AffineData z I l m T b e d where
  top : z.h=z.t^2*g₀
  next : b=z.h*r₀
  ratio : π r₀=4
  sixth : z.h=0 ∨ 2*π g₀*π w=π e*(-z.rhoL-10*π w)

variable [CharP (ResidueField V) 13]

theorem AffineData.reduce (a : AffineData z I l m T b e d)
    (h : Forced z H j I Z Q w) (hj : j≠0) (h4 : ((z.P.map π)^2).coeff 4≠0) :
    ∃ g₀ r₀, ReducedTop z I w l m T b e d g₀ r₀ := by
  have hw := h.live_value hj h4
  obtain ⟨s,hs,he⟩ := h.parameter hj hw
  have hh := a.three h.square he
  obtain ⟨h6,h5,h3⟩ := h.full.arrow_read a.basis hs
  have hf := h5.trans_ne hw
  obtain ⟨k,hk,hk'⟩ := hh.ratio z.live hf
  obtain ⟨hl,hm⟩ := a.basis.linear_zero (z:=z)
  obtain ⟨r₀,hr,hr'⟩ := hh.middle z.live a.small hl hm (a.slope.trans_ne (neg_ne_zero.mpr h4))
    (by rw [h3,h5]) hk hk'
  obtain ⟨g₀,hg,hg'⟩ := hh.bound z.small hk hr hr'
  refine ⟨g₀,r₀,a,hg,hr,hr',?_⟩
  exact hg'.imp_right (fun ht => Three.residue_rule z.small a.small hr' h5 h6 hk' ht two_unit13)

noncomputable def reducedQuot (l m g₀ r₀ e d : V) :=
  C g₀*quadBase l m^2+C (g₀*r₀)*quadBase l m+C e*X+C d

variable {g₀ r₀ : V}

omit [CharP (ResidueField V) 13] in
lemma ReducedTop.full (a : ReducedTop z I w l m T b e d g₀ r₀) :
    I=C (z.t^2)*reducedQuot l m g₀ r₀ e d := by
  rw [a.shape,a.next,a.top]
  unfold reducedQuot;simp only [map_mul,map_pow];ring

omit [CharP (ResidueField V) 13] in
lemma ReducedTop.leading (a : ReducedTop z I w l m T b e d g₀ r₀) :
    (reducedQuot l m g₀ r₀ e d).map π =
      C (π g₀)*(X^2*(X-1)^2+4*X*(X-1))+
        C (((z.P.map π)^2).coeff 4)*(1-X) := by
  obtain ⟨hl,hm⟩ := a.basis.linear_zero (z:=z)
  have hd : (quadBase l m).map π=X*(X-1) := by
    simp only [quadBase,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,hl,hm,map_neg,map_one,map_zero]
    ring
  unfold reducedQuot
  rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,hd,Polynomial.map_C,
    Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,map_mul,a.ratio,
    a.slope,a.constant]
  simp only [map_mul,map_ofNat,map_neg];ring

end MF01.LastGate.ContactLift.Ends.Twins
