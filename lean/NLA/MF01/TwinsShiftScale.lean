import NLA.MF01.TwinsShiftOrders

/-! Recover divisibility by the original scale and distinguish equal
quadratic parameters by one explicit coefficient. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a s t k : V} {P U : V[X]} {x y v u : ResidueField V}
variable [CharP (ResidueField V) 13]

lemma ShiftPair.scale (h : ShiftPair z a P U)
    (e : Initial z H 0) (hl : HighCenter (z.P.map π) (z.U.map π) H 0 b)
    (lo : LeftOrders z H Q u) :
    ∃ x y v, AtOrder z.t (P.coeff 5) x ∧ AtOrder z.t (P.coeff 3) y ∧
      AtOrder z.t (P.coeff 1) v ∧ ShiftMatrix b u 1 x y v := by
  obtain ⟨s,k,f,g,j,r,N,hs,ht,hf,hg,hj,hr,hN,hn⟩ :=
    Pair.next_scale (0:V[X]) (P.coeff 5) (P.coeff 3) (P.coeff 1) 0 z.live
  have hp : AtOrder s (P.coeff 5) (π f) := ⟨f,hf,rfl⟩
  have hq : AtOrder s (P.coeff 3) (π g) := ⟨g,hg,rfl⟩
  have hv : AtOrder s (P.coeff 1) (π j) := ⟨j,hj,rfl⟩
  have hm := h.matrix e hl lo hs ht hp hq hv
  have hz := (mul_eq_zero.mp hr.symm).resolve_left hs
  have he := (mul_eq_zero.mp hN.symm).resolve_left (C_ne_zero.mpr hs)
  simp only [hz,he,map_zero,Polynomial.map_zero,ne_eq,not_true_eq_false,or_false] at hn
  have hk := hm.live hl.live hn
  exact ⟨_,_,_,hp.unscale ht hk,hq.unscale ht hk,hv.unscale ht hk,hm.normal hk⟩

lemma ShiftMatrix.characteristic {F : Type*} [Field F] [CharP F 13] {b u x y v : F}
    (h : ShiftMatrix b u 1 x y v) (hb : b≠0) (hu : 10*b^5=10*u^5) :
    2*(8*b^2*x+7*b*y+v)/b=2*(u^3+b^2*u-2*b^3) ∧
    (2*(u^3+b^2*u-2*b^3)=0 ↔ b=u) := by
  have hp := Outer.thirteen (R:=F)
  have h10 : (10:F)≠0 := by
    exact_mod_cast (show ((10:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣10) ((CharP.cast_eq_zero_iff _ 13 10).mp hz))
  have h5 := mul_left_cancel₀ h10 hu
  obtain ⟨hx,hy,hv⟩ := h.solve
  constructor
  · apply (div_eq_iff hb).mpr
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination 16*hx+14*hy+2*hv-2*u*h5+(2*b^3*u^3-8*u^6-8*b^6)*hp
  constructor
  · intro h0
    have ha := (mul_eq_zero.mp h0).resolve_left two_unit13
    apply mul_left_cancel₀ (pow_ne_zero 5 hb)
    linear_combination (u^3+6*b*u^2-b^2*u-4*b^3)*ha+(u+6*b)*h5+
      (b^4*u^2-b^6)*hp
  rintro rfl
  ring

lemma ShiftPair.char_read (h : ShiftPair z a P U)
    (e : Initial z H 0) (hl : HighCenter (z.P.map π) (z.U.map π) H 0 b)
    (hr : HighCenter (z.Q.map π) (z.W.map π) H 0 u) (lo : LeftOrders z H Q u) :
    AtOrder z.t (13*a^5) (2*(u^3+b^2*u-2*b^3)) ∧
      (2*(u^3+b^2*u-2*b^3)=0 ↔ b=u) := by
  obtain ⟨x,y,v,h5,h3,h1,hm⟩ := h.scale e hl lo
  obtain ⟨ht,he⟩ := hm.characteristic hl.live (hl.upper.symm.trans hr.upper)
  have hh := (h.estimate hl h5 h3 h1).1
  rw [ht] at hh
  exact ⟨hh,he⟩

end MF01.LastGate.ContactLift.Ends.Twins
