import NLA.MF01.TwinsEvenUnits

/-! A genuine quartic forces the right center to be zero, nonvanishing of
both transverse differences and a unit determinant for the odd rows. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a d u : ResidueField V}

structure RegularEven (z : Chart r) (H : ResidueField V) (w : V) (b d u : ResidueField V) : Prop where
  live : b≠0
  fourth : d≠0
  left : Read (z.P.map π) (z.U.map π) (four 0 b 0 d) H 0
  right : HighCenter (z.Q.map π) (z.W.map π) H 0 u
  upper : H= -2*b*(d-6*b^2)*(d+3*b^2)
  lower : z.leftTwo=7*b^3+2*b*d
  law : quarticLaw b d u=0
  low : z.leftTwo≠innerTwo z.Q z.W
  high : highEntry H (z.P.map π) (z.U.map π)≠highEntry H (z.Q.map π) (z.W.map π)
  delay : AtOrder z.t w 0
  unit : responseDet (z.P.map π) (z.U.map π)≠0
  cofactors : Cofactors z.t z.P z.U (4*z.leftTwo-12*u^3) (10*H)
    (u^6-oddOffset H (z.P.map π) (z.U.map π))

variable [CharP (ResidueField V) 13]

theorem Measured.regular_even (h : Measured z H 0 I Z Q w) (hn : H≠0)
    (r₀ : HighCenter (z.Q.map π) (z.W.map π) H a u) (he : a*(a^2+u)=0)
    (e : EvenMatch z H w a u) : a=0 ∧ ∃ b d, RegularEven z H w b d u := by
  obtain ⟨b,d,hb,hd,hL,hh,hρ,hB,hE,_,hc⟩ := e
  have lo := h.left_orders hn r₀ he (.inl hρ)
  have co := lo.cofactors h.toInitial
  have hf := hh.symm.trans r₀.upper
  obtain ⟨hg,ht⟩ := hL.even_law (u:=u) hh h.left.sixth
  have hy := co.compatible
  rw [hB,hg] at hy
  have hl := (mul_eq_zero.mp hy).resolve_left hd
  have h1 := even_law_lower hb hd r₀.live hf hl
  have h2 := even_law_upper hb hd r₀.live hf hl
  have h3 := even_law_regular hb hd r₀.live hf hl
  obtain ⟨ha,hw⟩ := (hc.resolve_left h1).resolve_left h2
  subst a
  refine ⟨rfl,b,d,hb,hd,hL,r₀,hh,hB,hl,?_,?_,hw,?_,co⟩
  · rw [hB,innerTwo,r₀.lower];exact h1
  · rw [hE,r₀.entry];exact h2
  rw [ht]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero three_live hb) hd) h3

def RegularHigh (z : Chart r) (H : ResidueField V) (w : V) : Prop :=
  (∃ a u, HighCenter (z.Q.map π) (z.W.map π) H a u ∧ a*(a^2+u)=0 ∧ CenterMatch z H w a u) ∨
  (∃ b d u, RegularEven z H w b d u)

def RegularPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w ∧
      (H=0 → LaterInput z j ∧ ∃ u v l k y, Displacements z j Z w u v l k y) ∧
      (H≠0 → j=0 ∧ RegularHigh z H w ∧ FirstOrders z H Q)

theorem regular_pairs (h : RecoveredPairs c) : RegularPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,hs⟩ := first_orders_pairs h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,?_⟩
  intro hn
  have hj := (mul_eq_zero.mp hh.separate).resolve_left hn
  subst j
  obtain ⟨⟨a,u,ha,he,hc⟩,_,_,ho⟩ := hs hn
  refine ⟨rfl,?_,ho⟩
  rcases hc with h1|h2
  · exact .inl ⟨a,u,ha,he,h1⟩
  obtain ⟨_,b,d,hE⟩ := hh.regular_even hn ha he h2
  exact .inr ⟨b,d,u,hE⟩

end MF01.LastGate.ContactLift.Ends.Twins
