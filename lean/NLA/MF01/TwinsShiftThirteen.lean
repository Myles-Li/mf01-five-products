import NLA.MF01.TwinsShiftValue

/-! Keep the normalized endpoint value on the same side as the
thirteenth power. The resulting equality also covers equal parameters. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a s t k : V} {P U : V[X]} {x y v u : ResidueField V}
variable {L R : V[X]}

lemma ValueJets.shift_thirteen [CharP (ResidueField V) 13]
    (e : ValueJets Z t w L R) (hd : Z.natDegree≤6)
    (hs : π t=0) (hb : b^5=u^5)
    (hl : AtOrder t (Z.coeff 2) (9*b^7))
    (hr : AtOrder t ((taylor 1 Z+C w).coeff 2) (9*u^7))
    (hL : AtOrder t (4*(Z.coeff 3-a^13)) (12*b^7+40*b^4*u^3-176*b*u^6))
    (hR : AtOrder t (4*(taylor 1 Z+C w).coeff 3) (7*u^7)) :
    AtOrder t (a^13+20*w) (b^4*u*(u-b)*(3*u+8*b)) := by
  obtain ⟨p,hp,hp'⟩ := hl
  obtain ⟨q,hq,hq'⟩ := hr
  obtain ⟨l,hl,hl'⟩ := hL
  obtain ⟨r,hr,hr'⟩ := hR
  have h0 := e.left 0 (by decide)
  have h1 := e.left 1 (by decide)
  have g0 := e.right 0 (by decide)
  have g1 := e.right 1 (by decide)
  norm_num only [coeff_add,coeff_C,add_zero,if_false,if_true,Nat.reduceSub] at h0 h1 g0 g1 hq hr
  apply AtOrder.scalar (a:=4) (y:=80*t^2*(R.coeff 0-L.coeff 0)-
    40*t*(L.coeff 1+R.coeff 1)+16*(q-p)-l-r)
  · rw [map_ofNat,show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  · linear_combination 4*cubic_sum hd-hl-hr+80*(g0-h0)-40*(h1+g1)+16*(hq-hp)
  simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,hs,hp',hq',hl',hr']
  linear_combination -(137*u^2+176*b*u)*hb+
    (9*b^5*u^2+16*b^6*u-12*b^7-4*b^4*u^3)*(Outer.thirteen (R:=ResidueField V))

lemma fifth_equal {F : Type*} [Field F] [CharP F 13] {b u : F}
    (h : 10*b^5=10*u^5) : b^5=u^5 := by
  have h10 : (10:F)≠0 := by
    exact_mod_cast (show ((10:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣10) ((CharP.cast_eq_zero_iff _ 13 10).mp hz))
  exact mul_left_cancel₀ h10 h

lemma fifth_not_six {F : Type*} [Field F] [CharP F 13] {b u : F}
    (hb : b≠0) (h : b^5=u^5) : 3*u+8*b≠0 := by
  intro he
  have hp := Outer.thirteen (R:=F)
  have hu : u=6*b := by
    apply mul_left_cancel₀ three_live
    linear_combination he-2*b*hp
  rw [hu] at h
  apply pow_ne_zero 5 hb
  linear_combination -h-598*b^5*hp

theorem CubicScale.endpoint [CharP (ResidueField V) 13] (c₀ : CubicScale z b u a P U)
    (h : Measured z H 0 I Z Q w) (hl : HighCenter (z.P.map π) (z.U.map π) H 0 b)
    (hr : HighCenter (z.Q.map π) (z.W.map π) H 0 u) :
    AtOrder z.t (a^13+20*w) (b^4*u*(u-b)*(3*u+8*b)) := by
  obtain ⟨m,n,p,q,e⟩ := h.endpoints
  obtain ⟨h2,h3⟩ := c₀.left_value h e hl hr
  obtain ⟨r2,r3⟩ := (h.first_contact e).axis_middle h e hr
  obtain ⟨L,R,hv⟩ := h.middle_jets
  exact hv.shift_thirteen h.full.degree z.small (fifth_equal (hl.upper.symm.trans hr.upper))
    h2 r2 h3 r3

end MF01.LastGate.ContactLift.Ends.Twins
