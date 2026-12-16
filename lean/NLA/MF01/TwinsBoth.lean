import NLA.MF01.TwinsValues

/-! Identify both values and derivatives of the same complete
quotient in the original coordinate, without shifting the clusters. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


namespace Chart.Layer
variable (l : Layer z I Z w) (h : Initial z H j)
include l h

lemma left_values : ∃ x y, Values z.t I (z.P.map π) (z.U.map π) H x y := by
  obtain ⟨A,D,hA,ha,hD,hd⟩ := z.zoom_left
  have he : Window 12 z.t c.S c.B I Z A D := by
    refine ⟨z.live,hA,hD,?_⟩
    rw [← l.quotient,← z.gap_eq,sub_sub_cancel]
    exact c.left
  exact he.values z.small (by decide) ha hd h.left

lemma right_values : ∃ x y, Values z.t (taylor 1 I) (z.Q.map π) (z.W.map π) H x y := by
  obtain ⟨A,D,hA,ha,hD,hd⟩ := z.zoom_right
  have he : Window 14 z.t (taylor 1 c.S) (taylor 1 c.B)
      (taylor 1 I) (taylor 1 Z+C w) A D := by
    refine ⟨z.live,hA,hD,?_⟩
    have ht : c.P-C c.θ=c.S^2-C (z.t^10)*(c.B*I+C (z.t^3)*(Z+C w)) := by
      rw [mul_add (C (z.t^3)),← add_assoc,← l.quotient,mul_add (C (z.t^10)),
        ← sub_sub,← z.gap_eq,sub_sub_cancel,l.endpoint]
      simp only [map_mul,map_pow];ring
    have hh := Local.shift.mp c.right
    rw [ht,map_sub,taylor_pow,taylor_mul,taylor_C,map_add,taylor_mul,taylor_mul,
      taylor_C,map_add,taylor_C] at hh
    exact hh
  exact he.values z.small (by decide) ha hd h.right

end Chart.Layer

structure Both (z : Chart r) (H : ResidueField V) (I : V[X]) (x y u v : V) : Prop where
  left : Values z.t I (z.P.map π) (z.U.map π) H x y
  right : Values z.t (taylor 1 I) (z.Q.map π) (z.W.map π) H u v

lemma Forced.both (h : Forced z H j I Z Q w) : ∃ x y u v, Both z H I x y u v := by
  obtain ⟨x,y,hl⟩ := h.full.left_values h.toInitial
  obtain ⟨u,v,hr⟩ := h.full.right_values h.toInitial
  exact ⟨x,y,u,v,hl,hr⟩

variable {x y u v : V}

lemma Both.late [CharP (ResidueField V) 13] (b : Both z H I x y u v) (h : Late z H j) (hH : H=0) :
    π y=0 ∧ π v=0 ∧ π u=0 ∧ π x=((z.P.map π)^2).coeff 4 := by
  have hl := h.highL
  have hr := h.highR
  rw [Chart.l,← coeff_map,Polynomial.map_pow,b.left.fifth,hH,mul_zero,add_zero,mul_zero] at hl
  rw [Chart.q,← coeff_map,Polynomial.map_pow,b.right.fifth,hH,mul_zero,add_zero,mul_zero] at hr
  have hy := (mul_eq_zero.mp hl).resolve_left (by exact two_unit13)
  have hv := (mul_eq_zero.mp hr).resolve_left (by exact two_unit13)
  have h0 := (h.cases hH).1
  rw [b.right.fourth,hv,hH,mul_zero,mul_zero,add_zero,add_zero] at h0
  exact ⟨hy,hv,h0,by rw [b.left.fourth,hy,hH,mul_zero,mul_zero,add_zero,add_zero]⟩

end MF01.LastGate.ContactLift.Ends.Twins
