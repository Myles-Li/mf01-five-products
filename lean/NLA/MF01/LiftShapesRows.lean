import NLA.MF01.DepressedScaled
import NLA.MF01.BalancedTransfer
import NLA.MF01.LastZero

/-! Recover the centered constraints directly from FullRows. No Core
    or condition on the two contact orders is required. -/
open Polynomial
namespace MF01.LastGate.LiftShapes
variable {F : Type*} [Field F] [CharP F 13]
variable {P S B L E U : F[X]} {p d γ : F}
open Depressed

omit [CharP F 13] in
lemma first_square (r : FullRows P S B L E)
    (hr : reflect 32 P=pair p d*U+C γ*X^19) :
    (reflect 16 S)^2=pair p d*U+X^19*(C γ+reflect 12 (S^2-P)*X) := by
  have he : reflect 32 (S^2-P)=reflect 12 (S^2-P)*X^20 := rev_pad 20 r.degG
  rw [reflect_sub,sq,reflect_mul _ _ r.degS r.degS,← sq,← sq S,hr] at he
  rw [sub_eq_iff_eq_add.mp he]
  ring1

lemma seven (r : FullRows P S B L E) (hu : Centered U)
    (hr : reflect 32 P=pair p d*U+C γ*X^19) : B.coeff 7=0 := by
  have h1 : (pair p d).coeff 1=0 := by rw [← const_d,pair_flat,coeff_zero]
  have hw0 : (reflect 16 S).coeff 0=1 := by
    rw [coeff_reflect,revAt_le (by decide : 0≤16)]
    exact r.topS
  have hw1 : (reflect 16 S).coeff 1=0 := by
    have he := coeff_dvd_sub (show X^19∣(reflect 16 S)^2-pair p d*U from
      ⟨_,by rw [first_square r hr,add_sub_cancel_left]⟩) (by decide : 1<19)
    rw [sq,next_product,next_product,h1,hw0,hu.second] at he
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination he
  have he := coeff_dvd_sub (rev_sq r.degB (by decide : 10≤8+8) r.degJ) (by decide : 1<10)
  rw [sq,next_product,show 8+8=16 by decide,hw1,coeff_reflect,coeff_reflect,
    revAt_le (by decide : 0≤8),revAt_le (by decide : 1≤8)] at he
  change B.coeff 8*B.coeff 7+B.coeff 7*B.coeff 8=0 at he
  rw [r.topB] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination he

lemma gap_next (r : FullRows P S B L E) (h7 : B.coeff 7=0) :
    (reflect 12 (S^2-P)).coeff 1=0 := by
  have hl := r.skewL
  rw [h7,zero_mul] at hl
  have hl3 := (mul_eq_zero.mp hl).resolve_left two_unit13
  rw [r.quotient,reflect_add,reflect_mul _ _ r.degB r.degL,rev_pad 4 r.degE,
    coeff_add,coeff_mul_X_pow',if_neg (by decide : ¬4≤1),next_product,
    coeff_reflect,coeff_reflect,coeff_reflect,coeff_reflect,
    revAt_le (by decide : 0≤8),revAt_le (by decide : 1≤8),
    revAt_le (by decide : 0≤4),revAt_le (by decide : 1≤4)]
  change B.coeff 8*L.coeff 3+B.coeff 7*L.coeff 4+0=0
  rw [hl3,h7,mul_zero,zero_mul,add_zero,add_zero]

lemma entry (r : FullRows P S B L E) (hu : Centered U)
    (hr : reflect 32 P=pair p d*U+C γ*X^19) :
    Data U (reflect 16 S) (pair p d) (reflect 12 (S^2-P)) γ (half p d) := by
  have hf : ContactFlow U (reflect 16 S) (pair p d) (C γ+reflect 12 (S^2-P)*X) := by
    refine ⟨hu.start,?_,natDegree_reflect_le.trans (max_le le_rfl r.degS),
      pair_flat _ _,pair_start _ _,first_square r hr,?_⟩
    · rw [coeff_reflect,revAt_le (by decide : 0≤16)]
      exact r.topS
    rw [coeff_add,coeff_C,coeff_mul_X,gap_next r (seven r hu hr),hu.second,
      mul_zero,zero_mul,if_neg (by decide),add_zero]
  obtain ⟨h17,h18,h19⟩ := tail_tests hf hu.second
  obtain ⟨h9,h5⟩ := read_rows r hf
  exact ⟨hu.start,hu.second,hu.degree,⟨p,d,rfl,rfl⟩,hf,h9,h17,h18,h19,h5,
    small hf,_,_,_,_,_,r,hr,rfl,rfl⟩

end MF01.LastGate.LiftShapes
