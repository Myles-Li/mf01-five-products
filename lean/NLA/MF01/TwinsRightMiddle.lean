import NLA.MF01.TwinsMiddleInterpolation

/-! Explicit readings of the middle column at the right even input. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}


variable [CharP F 13]

omit [CharP F 13] in
lemma HighCenter.zero_read (h : HighCenter P U H 0 b) :
    Read P U (four 0 b 0 0) H 0 := by
  simpa [highCubic] using h.input

omit [CharP F 13] in
lemma EvenLow.squares (ev : EvenLow P U) :
    (P^2).coeff 2=2*P.coeff 0*P.coeff 2 ∧
    (P^2).coeff 4=2*P.coeff 4*P.coeff 0+(P.coeff 2)^2 := by
  simp only [sq P,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,ev.p1,ev.p3]
  constructor <;> ring

lemma HighCenter.zero_middle (h : HighCenter P U H 0 b)
    (h6 : (P^2).coeff 6=H) :
    middleTwo P U H=9*b^7 ∧
    middleThird P U H 4 (2*H) (-84*b^2) (12*b) (10*b^6) 1=7*b^7 := by
  obtain ⟨p6,p4,p2,p0,u2,u0,_⟩ := h.zero_read.even_full
  obtain ⟨h2,h4⟩ := h.zero_read.even_low.squares
  have hp := Outer.thirteen (R:=F)
  simp only [middleThird,middleDrift,middleTwo,middleX,valueOdd5,valueOdd7,h2,h4,h6,
    p6,p4,p2,p0,u2,u0,h.upper]
  constructor
  · linear_combination -1843*b^7*hp
  linear_combination -138659*b^7*hp

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {x y u v : V}
variable [CharP (ResidueField V) 13]

lemma FirstContact.axis_middle (a : FirstContact z I Z Q w x y u v)
    (h : Measured z H 0 I Z Q w) (e : Both z H I x y u v)
    (hr : HighCenter (z.Q.map π) (z.W.map π) H 0 b) :
    AtOrder z.t ((taylor 1 Z+C w).coeff 2) (9*b^7) ∧
    AtOrder z.t (4*(taylor 1 Z+C w).coeff 3) (7*b^7) := by
  have ev := hr.zero_read.even_low
  have hy := (h.values5 e).2
  rw [ev.u3,zero_mul] at hy
  have h7 := (h.first_orders.axis b hr).right7
  have h5 : AtOrder z.t (z.Q.coeff 5) (-84*b^2) := by
    obtain ⟨k,hk,hk'⟩ := h7
    refine ⟨-z.Q.coeff 6*k,by rw [z.odd_right.1,hk];ring,?_⟩
    rw [map_mul,map_neg,← coeff_map,hr.roots.p6,hk'];ring
  obtain ⟨h2,h3⟩ := hr.zero_middle h.right.sixth
  have hv := a.right.weighted (m:=1) (p:= -84*b^2) (q:=12*b) e.right ev z.small
    ((mul_eq_zero.mp hy).resolve_left two_unit13) z.fitQ.degree z.fitQ.top z.fitW.degree
    z.fitW.top z.stepR (z.exactR 9 (by decide) (by decide)) (z.exactR 11 (by decide) (by decide))
    h.right.sixth (by rwa [one_mul]) (by rwa [one_mul]) (h.first_orders.axis b hr).right5
  rwa [one_mul,map_one,(h.derivatives e).high,h2,h3] at hv

end MF01.LastGate.ContactLift.Ends.Twins
