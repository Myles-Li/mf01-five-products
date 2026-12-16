import NLA.MF01.JetRow7_9
import NLA.MF01.Stretch7
namespace MF01.Whole7.Jet

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1300000

lemma checked_17 :
    check 1230 (subst powers 17 (layer raw.g 17).flat) (.leaf 17 result_17)=true := by
  decide +kernel

theorem at_17 {R : Type*} [CommRing R] (u : R) {z : R} (hz : z^23=0) :
    value ⟨scale*z,2*u,u^2+2,third z u,fourth z u⟩ raw.g 17 =
      eval (pt z u) result_17 := by
  rw [value,← Expr.at_flat,← subst_value z u (pow_correct u hz)
    (show 17≤25 by decide) (Expr.good_flat (by decide +kernel))]
  exact sound u hz checked_17

end MF01.Whole7.Jet
