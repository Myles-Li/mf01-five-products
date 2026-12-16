import NLA.MF01.JetRow7_21Part1

namespace MF01.Whole7.Jet
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

lemma join_21 : (layer raw.e 21).flat=frag21_0 ++ frag21_1 := by decide +kernel

theorem at_21 {R : Type*} [CommRing R] (u : R) {z : R} (hz : z^23=0) :
    value ⟨scale*z,2*u,u^2+2,third z u,fourth z u⟩ raw.e 21 =
      eval (pt z u) result_21 := by
  have h := at_frag21_0 u hz
  rw [show eval (pt z u) [] = 0 from rfl,zero_add] at h
  rw [value,← Expr.at_flat,join_21,eval_append,h,
    at_frag21_1 u hz]

end MF01.Whole7.Jet
