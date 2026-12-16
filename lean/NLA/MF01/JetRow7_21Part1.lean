import NLA.MF01.JetRow7_21Part0

namespace MF01.Whole7.Jet
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1300000

def frag21_1 : Terms := (((layer raw.e 21).flat.drop 359).take 359)


lemma check_frag21_1 :
    check 1420 (.add (.leaf 21 pre21_1) (subst powers 21 frag21_1))
      (.leaf 21 result_21)=true := by decide +kernel

lemma at_frag21_1 {R : Type*} [CommRing R] (u : R) {z : R} (hz : z^23=0) :
    eval (pt z u) pre21_1 +
      eval ⟨scale*z,2*u,u^2+2,third z u,fourth z u⟩ frag21_1 =
    eval (pt z u) result_21 := by
  rw [← subst_value z u (pow_correct u hz) (show 21≤25 by decide) (f:=frag21_1)
    (by decide +kernel)]
  exact sound u hz check_frag21_1

end MF01.Whole7.Jet
