import NLA.MF01.OrbitLiftOther
import NLA.MF01.OrbitExclude

/-! Recover d from the two orbit coordinates b and c. Only the
    quadratic equation and fifth-power row are used to recover it. -/
open MF01.ParamCheck
namespace MF01.LastGate.Orbit
variable {F : Type*} [Field F] [CharP F 13] {b c d l t : F}

theorem recover_d (h : scaledTests b c d l t) (hb : val b B=0) (hc : c=val b C) :
    d=val b D := by
  subst c
  obtain ⟨⟨-,hn,hq,-,-,-,hg⟩,-,-⟩ := h
  rcases Lift.roots hb hq with hd|hd
  · exact hd
  change Lift.fifth b (input3 b (val b C) d)=0 at hg
  rw [hd,Lift.other_input hb hn] at hg
  exact (left_ne_zero_of_mul_eq_one (Lift.inverse_gap hb) hg).elim

theorem exclude_bc (h : scaledTests b c d l t) (hb : val b B=0) (hc : c=val b C) : False :=
  exclude h hb hc (recover_d h hb hc)

end MF01.LastGate.Orbit
