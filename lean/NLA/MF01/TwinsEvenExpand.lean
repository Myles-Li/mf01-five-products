import NLA.MF01.TwinsOddRows

/-! Even inputs are substitutions in quadratic inputs. Recover the
needed coefficients using quadratic powers already available in the project. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {b d : F} {P U : F[X]}

lemma even_expand (b d : F) : four 0 b 0 d=Polynomial.expand F 2 (two b d) := by
  simp only [four,two,map_add,map_one,map_zero,zero_mul,add_zero,map_mul,map_pow,
    expand_C,expand_X];ring

lemma Read.even_rows (h : Read P U (four 0 b 0 d) 0 0) :
    P.coeff 6=7*b ∧ P.coeff 4=21*b^2+7*d ∧
    P.coeff 2=35*b^3+42*b*d ∧ P.coeff 0=35*b^4+105*b^2*d+21*d^2 ∧
    U.coeff 2=10*b ∧ U.coeff 0=45*b^2+10*d ∧
    P.coeff 1=0 ∧ P.coeff 3=0 ∧ U.coeff 1=0 := by
  have hp (i : ℕ) (hi : i≤8) : P.coeff (8-i)=
      if 2∣i then (two b d^7).coeff (i/2) else 0 := by
    rw [← coeff_expand (by decide : 0<2),map_pow,← even_expand,
      ← coeff_dvd_sub h.octic (by omega : i<10),coeff_reflect,revAt_le hi]
  have hu (i : ℕ) (hi : i≤4) : U.coeff (4-i)=
      if 2∣i then (two b d^10).coeff (i/2) else 0 := by
    rw [← coeff_expand (by decide : 0<2),map_pow,← even_expand,
      ← coeff_dvd_sub h.quartic (by omega : i<5),coeff_reflect,revAt_le hi]
  rw [hp 2 (by decide),hp 4 (by decide),hp 6 (by decide),hp 8 (by decide),
    hu 2 (by decide),hu 4 (by decide),hp 7 (by decide),hp 5 (by decide),hu 3 (by decide)]
  norm_num [two,quad_coeff,Finset.sum_range_succ,Nat.choose]
  repeat' constructor
  all_goals ring

end MF01.LastGate.ContactLift.Ends.Twins
