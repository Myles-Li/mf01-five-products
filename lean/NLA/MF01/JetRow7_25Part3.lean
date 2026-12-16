import NLA.MF01.JetRow7_25Part2

namespace MF01.Whole7.Jet
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1300000

def frag25_3 : Terms := (((layer raw.e 25).flat.drop 972).take 324)


lemma check_frag25_3 :
    check 1600 (.add (.leaf 25 pre25_3) (subst powers 25 frag25_3))
      (.leaf 25 result_25)=true := by decide +kernel

lemma at_frag25_3 {R : Type*} [CommRing R] (u : R) {z : R} (hz : z^23=0) :
    eval (pt z u) pre25_3 +
      eval ⟨scale*z,2*u,u^2+2,third z u,fourth z u⟩ frag25_3 =
    eval (pt z u) result_25 := by
  rw [← subst_value z u (pow_correct u hz) (show 25≤25 by decide) (f:=frag25_3)
    (by decide +kernel)]
  exact sound u hz check_frag25_3

end MF01.Whole7.Jet
