import NLA.MF01.TwinsShiftThird

/-! At the residual cubic the correction from the other end cancels.
The left third response now involves only the two quadratic parameters. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a s t k : V} {P U : V[X]} {x y v u : ResidueField V}
variable {m n p q : V}
variable [CharP (ResidueField V) 13]

omit [CharP (ResidueField V) 13] in
lemma HighCenter.even_drift {F : Type*} [Field F] [CharP F 13]
    {P U : F[X]} {H b : F} (h : HighCenter P U H 0 b) :
    oddOffset H P U=11*b^6 ∧ middleDrift P U H (-4) (-2*H)=0 ∧ U.coeff 2=10*b := by
  obtain ⟨_,p4,p2,p0,u2,u0,_,_,_,u3,_⟩ := h.zero_read.even_full
  obtain ⟨h2,h4⟩ := h.zero_read.even_low.squares
  have hp := Outer.thirteen (R:=F)
  refine ⟨?_,?_,u2⟩
  · rw [oddOffset,h4,p4,p0,p2,u3]
    linear_combination -4147*b^6*hp
  rw [middleDrift,middleTwo,middleX,h2,h4,u0,u2,p0,p2,p4,h.upper]
  linear_combination 119600*b^7*hp

omit [CharP (ResidueField V) 13] in
lemma ShiftMatrix.value {F : Type*} [Field F] [CharP F 13] {b u x y v : F}
    (h : ShiftMatrix b u 1 x y v) :
    8*(9*b^4*y+9*b^3*v)-2*(10*b^5)*x-2*(10*b)*(u^6-11*b^6)=
      12*b^7+40*b^4*u^3-176*b*u^6 := by
  obtain ⟨hx,hy,hv⟩ := h.solve
  linear_combination 72*b*hy+72*b*hv-20*b*hx

lemma CubicScale.left_value (c₀ : CubicScale z b u a P U)
    (h : Measured z H 0 I Z Q w) (e : Both z H I m n p q)
    (hl : HighCenter (z.P.map π) (z.U.map π) H 0 b)
    (hr : HighCenter (z.Q.map π) (z.W.map π) H 0 u) :
    AtOrder z.t (Z.coeff 2) (9*b^7) ∧
    AtOrder z.t (4*(Z.coeff 3-a^13)) (12*b^7+40*b^4*u^3-176*b*u^6) := by
  obtain ⟨d,hd⟩ := (h.first_contact e).left
  have hn := (h.values5 e).1
  rw [hl.zero_read.even_low.u3,zero_mul] at hn
  obtain ⟨x,y,v,h5,h3,h1,he⟩ := c₀.matrix
  obtain ⟨ho,hD,h2⟩ := hl.even_drift
  have hh := c₀.pair.shifted_three hl h.toInitial h.full hd e.left
    ((mul_eq_zero.mp hn).resolve_left two_unit13) h5 h3 h1 (h.first_orders.axis u hr).left5
  rwa [(hl.zero_middle h.left.sixth).1,(h.derivatives e).low,hD,add_zero,ho,h2,
    hl.upper,he.value] at hh

end MF01.LastGate.ContactLift.Ends.Twins
