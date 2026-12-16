import NLA.MF01.EndsTripleRem
import NLA.MF01.OuterRoots

/-! The leading remainder points along a fixed line; the projected
square of the quotient is never on that line. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F] [CharP F 13]
variable {S B A L E : F[X]} {u : F}

def axis (B P : F[X]) : Prop :=
  project B P .sixth+project B P .fifth=0 ∧ project B P .skew=project B P .fifth

lemma read_e (hb : B=oct F) (h : Tail S B A L E)
    (hx : X^6∣A) (hy : (X-1)^4∣A+C u) :
    project B E .sixth=10*u ∧ project B E .fifth=3*u ∧ project B E .skew=3*u := by
  have hp := Outer.thirteen (R:=F)
  have he := remainder hb h hx hy
  have h7 := (oct_coeff hb).2.1
  simp only [project,he,h7,coeff_C_mul,coeff_X_pow_mul _ 3 3,coeff_X_pow_mul _ 3 2,
    coeff_X_pow_mul _ 3 1,coeff_X_pow_mul _ 3 0,v,coeff_add,coeff_sub,
    coeff_neg,coeff_mul_X]
  norm_num
  constructor
  · ring
  constructor
  · linear_combination -3*u*hp
  linear_combination 14*u*hp

lemma read_l (hb : B=oct F) (h : Tail S B A L E)
    (hx : X^6∣A) (hy : (X-1)^4∣A+C u) :
    L.coeff 1=10*u ∧ L.coeff 2=6*u ∧ L.coeff 3=4*L.coeff 4 := by
  have h1 := X_pow_dvd_iff.mp (quotient hb h hx hy) 1 (by decide)
  have h2 := X_pow_dvd_iff.mp (quotient hb h hx hy) 2 (by decide)
  have h3 := h.skewL
  rw [(oct_coeff hb).2.1] at h3
  norm_num [coeff_add,coeff_sub,coeff_C_mul,l,coeff_mul_X_pow,coeff_X] at h1 h2
  have hp := Outer.thirteen (R:=F)
  refine ⟨?_,?_,?_⟩
  · linear_combination h1-5*u*hp
  · linear_combination h2-9*u*hp
  apply mul_left_cancel₀ two_unit13
  linear_combination h3-L.coeff 4*hp

lemma read_q (hb : B=oct F) (h : Tail S B A L E)
    (hx : X^6∣A) (hy : (X-1)^4∣A+C u) :
    let z := L.coeff 4
    project B (L^2) .sixth=6*z^2-z*u ∧
    project B (L^2) .fifth=10*z^2+3*z*u ∧
    project B (L^2) .skew=3*z^2+10*z*u+4*u^2 := by
  obtain ⟨h1,h2,h3⟩ := read_l hb h hx hy
  obtain ⟨-,b7,b6,b5,b4,b3⟩ := oct_coeff hb
  have hp := Outer.thirteen (R:=F)
  have hn := h.degL
  have h5 := coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 4<5))
  have h6 := coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 4<6))
  have h7 := coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 4<7))
  have h8 := coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 4<8))
  have he (i : ℕ) := coeff_mul L L i
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => L.coeff j*L.coeff k)] at he
  simp only [project,rem8,coeff_sub,coeff_C_mul,b7,b6,b5,b4,b3,show L^2=L*L from sq _,he,
    Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,h.zeroL,h1,h2,h3,h5,h6,h7,h8]
  refine ⟨?_,?_,?_⟩
  · linear_combination L.coeff 4*u*hp
  · linear_combination 5*L.coeff 4*u*hp
  linear_combination (-2*(L.coeff 4)^2+30*L.coeff 4*u+32*u^2)*hp

end MF01.LastGate.ContactLift.Ends.Triple
