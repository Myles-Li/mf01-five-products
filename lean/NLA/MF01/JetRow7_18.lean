import NLA.MF01.JetRow7_17
import NLA.MF01.Stretch7
namespace MF01.Whole7.Jet

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1300000

lemma checked_18 :
    check 1280 (subst powers 18 (layer raw.g 18).flat) (.leaf 18 result_18)=true := by
  decide +kernel

theorem at_18 {R : Type*} [CommRing R] (u : R) {z : R} (hz : z^23=0) :
    value ⟨scale*z,2*u,u^2+2,third z u,fourth z u⟩ raw.g 18 =
      eval (pt z u) result_18 := by
  rw [value,← Expr.at_flat,← subst_value z u (pow_correct u hz)
    (show 18≤25 by decide) (Expr.good_flat (by decide +kernel))]
  exact sound u hz checked_18

end MF01.Whole7.Jet
