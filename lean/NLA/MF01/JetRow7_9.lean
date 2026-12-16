import NLA.MF01.JetPowers7
import NLA.MF01.Stretch7
namespace MF01.Whole7.Jet

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1300000

lemma checked_9 :
    check 860 (subst powers 9 (layer raw.j 9).flat) (.leaf 9 result_9)=true := by
  decide +kernel

theorem at_9 {R : Type*} [CommRing R] (u : R) {z : R} (hz : z^23=0) :
    value ⟨scale*z,2*u,u^2+2,third z u,fourth z u⟩ raw.j 9 =
      eval (pt z u) result_9 := by
  rw [value,← Expr.at_flat,← subst_value z u (pow_correct u hz)
    (show 9≤25 by decide) (Expr.good_flat (by decide +kernel))]
  exact sound u hz checked_9

end MF01.Whole7.Jet
