import NLA.MF01.CrossLiftTwist

open Polynomial
namespace MF01.LastGate.CrossLift.Weight
variable {F : Type*} [CommRing F]
variable (v : Fˣ) (z g f : F) (H A M B : F[X])

lemma entire_w : entire (wtU v 1 z)=twist v 26 (entire z) := by
  simp only [entire,pascal,plus,minus,monomial]
  norm_num [wtU,Units.val_pow_eq_pow_val,mul_pow]
  ring

lemma tail_w : tail (wtU v 1 z)=twist v 13 (tail z) := by
  simp only [tail,plus,monomial]
  norm_num [wtU,Units.val_pow_eq_pow_val,mul_pow]
  ring

lemma root_w :
    X^13*twist v 3 H+C (wtU v 19 g)*twist v (-3) A=twist v 16 (X^13*H+C g*A) := by
  rw [plus,show (16:ℤ)=13+3 by decide,prod,show (13:ℤ)=↑(13:ℕ) by decide,
    Xpow,show (↑(13:ℕ)+3:ℤ)=19+ -3 by decide,prod,constant]

lemma gap_w :
    gap (wtU v 1 z) (wtU v 19 g) (wtU v (-38) f) (twist v (-3) A) (twist v 6 M)=
      twist v (-6) (gap z g f A M) := by
  unfold gap
  rw [entire_w,tail_w,sq,sq,← prod,← prod,← constant v 19,← prod,
    show (26+6:ℤ)=19+13 by decide,← plus,← constant,← prod,
    show (-38+(19+13):ℤ)= -3+ -3 by decide,← minus]
  rfl

lemma packet_w :
    packet (wtU v 1 z) (wtU v 19 g) (wtU v (-38) f)
      (twist v (-3) A) (twist v 6 M) (twist v 8 B)=
    let p := packet z g f A M B
    ⟨wtU v (-18) p.t4,wtU v (-17) p.t3,wtU v (-16) p.t2,wtU v (-15) p.t1,
      wtU v (-17) p.first,wtU v (-13) p.second⟩ := by
  simp only [packet,gap_w,read,coeff]
  norm_num [mul,sub,twice]

end MF01.LastGate.CrossLift.Weight
