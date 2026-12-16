import NLA.MF01.OrbitResultant

/-! Conditional on the three explicit orbit equations only. The reduction
    to these equations remains separate from this last-step exclusion. -/
open MF01.ParamCheck
namespace MF01.LastGate.Orbit
variable {F : Type*} [Field F] [CharP F 13] {b c d l t : F}

theorem exclude (h : scaledTests b c d l t)
    (hb : val b B=0) (hc : c=val b C) (hd : d=val b D) : False := by
  have he := input_eq hb hc hd h.1.2.1
  have h17 := h.1.2.2.2.1
  have hr := h.2.2
  rw [he] at h17 hr
  rw [recover_l hb h17] at hr
  exact (left_ne_zero_of_mul_eq_one (inverse_R hb)) hr

end MF01.LastGate.Orbit
