import NLA.MF01.JetRow7_18
import NLA.MF01.Stretch7
namespace MF01.Whole7.Jet

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1300000

lemma checked_19 :
    check 1320 (subst powers 19 (layer raw.g 19).flat) (.leaf 19 result_19)=true := by
  decide +kernel

theorem at_19 {R : Type*} [CommRing R] (u : R) {z : R} (hz : z^23=0) :
    value ⟨scale*z,2*u,u^2+2,third z u,fourth z u⟩ raw.g 19 =
      eval (pt z u) result_19 := by
  rw [value,← Expr.at_flat,← subst_value z u (pow_correct u hz)
    (show 19≤25 by decide) (Expr.good_flat (by decide +kernel))]
  exact sound u hz checked_19

end MF01.Whole7.Jet
