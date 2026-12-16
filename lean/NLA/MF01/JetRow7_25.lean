import NLA.MF01.JetRow7_25Part3

namespace MF01.Whole7.Jet
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

lemma join_25 : (layer raw.e 25).flat=frag25_0 ++ frag25_1 ++ frag25_2 ++ frag25_3 := by decide +kernel

theorem at_25 {R : Type*} [CommRing R] (u : R) {z : R} (hz : z^23=0) :
    value ⟨scale*z,2*u,u^2+2,third z u,fourth z u⟩ raw.e 25 =
      eval (pt z u) result_25 := by
  have h := at_frag25_0 u hz
  rw [show eval (pt z u) [] = 0 from rfl,zero_add] at h
  rw [value,← Expr.at_flat,join_25,eval_append,eval_append,eval_append,h,
    at_frag25_1 u hz,at_frag25_2 u hz,at_frag25_3 u hz]

end MF01.Whole7.Jet
