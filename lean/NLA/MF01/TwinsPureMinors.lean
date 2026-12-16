import NLA.MF01.TwinsPureTests

/-! Reduce the determinant and two binary resultants to scalar constraints. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13]
variable {p q a b c e h l A H r : F}

lemma pureTests.cubic (t : pureTests p a b c 0 (-l) l) (hc : c≠0) (hl : l≠0) :
    b=10*a := by
  have h5 : (5:F)≠0 := by
    exact_mod_cast (show ((5:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣5) ((CharP.cast_eq_zero_iff _ 13 5).mp hz))
  have hd := t.1
  simp only [triple,det3] at hd
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h5 hc) hl)
  linear_combination hd-(238*a-33*b)*c*l*(Outer.thirteen (R:=F))

lemma pureTests.determinant (t : pureTests p 0 b 0 e h l) (hb : b≠0) (he : e≠0) :
    h=l := by
  have h6 : (6:F)≠0 := by
    exact_mod_cast (show ((6:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣6) ((CharP.cast_eq_zero_iff _ 13 6).mp hz))
  have hd := t.1
  simp only [triple,det3] at hd
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h6 hb) he)
  linear_combination -hd+(26*h-6*l)*b*e*(Outer.thirteen (R:=F))

lemma pureTests.first_minor (t : pureTests p 0 b 0 e h l) (hb : b≠0) (hh : h≠0) :
    b*h*p^2+2*e^2=0 := by
  have h16 : (16:F)≠0 := by rw [show (16:F)=2^4 by norm_num];exact pow_ne_zero _ two_unit13
  have he := t.2 .sixth .fifth
  simp only [triple] at he
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h16 hb) hh)
  linear_combination he-352*b*h*e^2*(Outer.thirteen (R:=F))

lemma pureTests.silent (t : pureTests p 0 b 0 0 h (p^2*A^2)) (hb : b≠0) (ha : A≠0) :
    p=0 := by
  by_contra hp
  have hh : h=0 := by
    by_contra hn
    have he := t.first_minor hb hn
    rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] at he
    exact mul_ne_zero (mul_ne_zero hb hn) (pow_ne_zero _ hp) he
  have he := t.2 .sixth .skew
  have h4 : (4:F)≠0 := by rw [show (4:F)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  simp only [triple,hh,mul_zero,zero_mul,sub_zero,zero_sub,add_zero,sub_self] at he
  exact mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _
    (mul_ne_zero hb (neg_ne_zero.mpr (mul_ne_zero h4 (mul_ne_zero
      (pow_ne_zero _ hp) (pow_ne_zero _ ha)))))) he

lemma pureTests.visible
    (t : pureTests p 0 b 0 (q^2*r) ((q^2*H-p^2*A)*A) (p^2*A^2))
    (hb : b≠0) (ha : A≠0) (hH : H≠0) (he : q^2*r≠0) :
    8*r^2+b*H^2=0 := by
  have hq := (mul_ne_zero_iff.mp he).1
  have hd := t.determinant hb he
  have hs : q^2*H=2*p^2*A := by
    apply mul_right_cancel₀ ha
    linear_combination hd
  have hh : (q^2*H-p^2*A)*A≠0 := by
    apply mul_ne_zero _ ha
    intro hz
    apply mul_ne_zero hq hH
    linear_combination 2*hz-hs
  have hm := t.first_minor hb hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  linear_combination 4*hm+b*(q^2*H-2*p^2*A)*hs

end MF01.LastGate.ContactLift.Ends.Twins
