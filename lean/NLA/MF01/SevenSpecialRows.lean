import NLA.MF01.SevenTableHigh
import NLA.MF01.SevenTableZero

/-! Read the four relations from the scaled row system. The elimination
of the separation parameter uses the unit 3 in characteristic 13. -/
open Polynomial
namespace MF01.Seven.Special
open Digits13 Digits13.Form Code LastGate
variable {F : Type*} [Field F] [CharP F 13] {x y z u t : F} {U : F[X]}

lemma unit_three : (3:F)≠0 := by
  exact_mod_cast (show ((3:ℕ):F)≠0 from fun h =>
    (by decide : ¬13∣3) ((CharP.cast_eq_zero_iff _ 13 _).mp h))

namespace High

lemma solve_separation (hs : series x y z oneList=U) (h : Chart.System U u t) :
    ev x y z separation=u := by
  have e := same x y z checkFourth
  rw [p7_4_eq,eval_atPow,hs,ev_num] at e
  have f := checked x y z checkFirst
  rw [r17_eq,readY,hs] at f
  have g := h.first
  simp only [Chart.Y,Chart.lam,show 13≤17 by decide,if_true,show 17-13=4 by rfl,e] at f g
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (3:F)*(ev x y z separation-u)=0 from ?_)).resolve_left unit_three
  linear_combination g-f-3*(ev x y z separation-u)*(zero13 (F:=F))

theorem solution (hs : series x y z oneList=U) (h : Chart.System U u t)
    (hz : z≠0) : Solution x y z u t := by
  have he := solve_separation hs h
  refine ⟨?_,?_,?_,?_,he,?_,hz⟩
  · rw [← same x y z checkSecond,r18_eq,readY,hs,he,h.second]
  · rw [← same x y z checkQuot,quot_eq,read21,hs,he,h.quotient]
  · rw [← same x y z checkResidue,h5_eq,readH,hs,he,h.residue]
  · rw [← same x y z checkMinor,minor_eq,readDet,hs,he,h.det]
  · rw [← same x y z checkTheta,ev_mul,ev_neg,eval_2,r19_eq,readY,hs,he,← h.theta]

end High

namespace Zero

lemma algebra (hz : z≠0) (ha : x^2*z+x*y^2=0) (hb : -x^3*y+3*z^3=0)
    (hc : 5*(x*z+y^2)-x^5+8*x*y*z^2+9*y^3*z=0) : False := by
  have hn := mul_ne_zero (unit_three (F:=F)) (pow_ne_zero 3 hz)
  have hx : x≠0 := by intro he; apply hn; simpa [he] using hb
  have hy : y≠0 := by intro he; apply hn; simpa [he] using hb
  have hg : x*z+y^2=0 := (mul_eq_zero.mp (show x*(x*z+y^2)=0 by
    linear_combination ha)).resolve_left hx
  have hv : x^6+y^5=0 := by
    linear_combination -x*hc+(5*x+8*x*y*z+y^3)*hg
  apply mul_ne_zero (two_unit13 (F:=F)) (pow_ne_zero 6 hy)
  linear_combination -x^3*hb-y*hv+3*((x*z)^2-x*z*y^2+y^4)*hg

theorem exclude (hs : series x y z zeroList=U) (h : Chart.System U 1 t)
    (hz : z≠0) : False := by
  have a := same x y z checkFirst
  have b := same x y z checkQuot
  have c := same x y z checkResidue
  rw [r17_eq,readY,hs,ev_one,h.first] at a
  rw [quot_eq,read21,hs,ev_one,h.quotient] at b
  rw [h5_eq,readH,hs,ev_one,h.residue] at c
  apply algebra (x:=x) (y:=y) hz
  · simpa using a.symm
  · simpa using b.symm
  · simpa using c.symm

end Zero
end MF01.Seven.Special
