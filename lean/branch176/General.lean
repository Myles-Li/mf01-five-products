import Rows176
import NLA.MF01.LastNine
import Mathlib.Tactic.LinearCombination
open Polynomial
namespace MF01.Fibre.General
variable {F : Type*} [Field F] [CharP F 13]
set_option maxHeartbeats 26000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

structure Eqns (T : F) (p : Pt F) (s b l : ℕ → F) : Prop where
  s1 : (7*(((0+(1*(1+(2*p.z))))+((12*(3*p.z))*1))+(12*0)))=(s 1)
  s2 : (7*((((0+(1*(T+(3*p.z^2))))+((12*(3*p.z))*(1+(2*p.z))))+((3*p.z^2)*1))+(12*(0+((s 1)*(s 1))))))=(s 2)
  s3 : (7*(((((0+(1*p.c))+((12*(3*p.z))*(T+(3*p.z^2))))+((3*p.z^2)*(1+(2*p.z))))+((12*p.z^3)*1))+(12*((0+((s 1)*(s 2)))+((s 2)*(s 1))))))=(s 3)
  s4 : (7*(((((0+(1*p.d))+((12*(3*p.z))*p.c))+((3*p.z^2)*(T+(3*p.z^2))))+((12*p.z^3)*(1+(2*p.z))))+(12*(((0+((s 1)*(s 3)))+((s 2)*(s 2)))+((s 3)*(s 1))))))=(s 4)
  s5 : (7*(((((0+(1*p.e))+((12*(3*p.z))*p.d))+((3*p.z^2)*p.c))+((12*p.z^3)*(T+(3*p.z^2))))+(12*((((0+((s 1)*(s 4)))+((s 2)*(s 3)))+((s 3)*(s 2)))+((s 4)*(s 1))))))=(s 5)
  s6 : (7*(((((0+((12*(3*p.z))*p.e))+((3*p.z^2)*p.d))+((12*p.z^3)*p.c))+p.g)+(12*(((((0+((s 1)*(s 5)))+((s 2)*(s 4)))+((s 3)*(s 3)))+((s 4)*(s 2)))+((s 5)*(s 1))))))=(s 6)
  s7 : (7*(((0+((3*p.z^2)*p.e))+((12*p.z^3)*p.d))+(12*((((((0+((s 1)*(s 6)))+((s 2)*(s 5)))+((s 3)*(s 4)))+((s 4)*(s 3)))+((s 5)*(s 2)))+((s 6)*(s 1))))))=(s 7)
  s8 : (7*((0+((12*p.z^3)*p.e))+(12*(((((((0+((s 1)*(s 7)))+((s 2)*(s 6)))+((s 3)*(s 5)))+((s 4)*(s 4)))+((s 5)*(s 3)))+((s 6)*(s 2)))+((s 7)*(s 1))))))=(s 8)
  s9 : (7*(0+(12*((((((((0+((s 1)*(s 8)))+((s 2)*(s 7)))+((s 3)*(s 6)))+((s 4)*(s 5)))+((s 5)*(s 4)))+((s 6)*(s 3)))+((s 7)*(s 2)))+((s 8)*(s 1))))))=(s 9)
  s10 : (7*(0+(12*(((((((((0+((s 1)*(s 9)))+((s 2)*(s 8)))+((s 3)*(s 7)))+((s 4)*(s 6)))+((s 5)*(s 5)))+((s 6)*(s 4)))+((s 7)*(s 3)))+((s 8)*(s 2)))+((s 9)*(s 1))))))=(s 10)
  s11 : (7*(0+(12*((((((((((0+((s 1)*(s 10)))+((s 2)*(s 9)))+((s 3)*(s 8)))+((s 4)*(s 7)))+((s 5)*(s 6)))+((s 6)*(s 5)))+((s 7)*(s 4)))+((s 8)*(s 3)))+((s 9)*(s 2)))+((s 10)*(s 1))))))=(s 11)
  s12 : (7*(0+(12*(((((((((((0+((s 1)*(s 11)))+((s 2)*(s 10)))+((s 3)*(s 9)))+((s 4)*(s 8)))+((s 5)*(s 7)))+((s 6)*(s 6)))+((s 7)*(s 5)))+((s 8)*(s 4)))+((s 9)*(s 3)))+((s 10)*(s 2)))+((s 11)*(s 1))))))=(s 12)
  s13 : (7*(((12*p.z^13)*(0+(1*1)))+(12*((((((((((((0+((s 1)*(s 12)))+((s 2)*(s 11)))+((s 3)*(s 10)))+((s 4)*(s 9)))+((s 5)*(s 8)))+((s 6)*(s 7)))+((s 7)*(s 6)))+((s 8)*(s 5)))+((s 9)*(s 4)))+((s 10)*(s 3)))+((s 11)*(s 2)))+((s 12)*(s 1))))))=(s 13)
  s14 : (7*(((12*p.z^13)*((0+(1*(1+(2*p.z))))+((12*(3*p.z))*1)))+(12*(((((((((((((0+((s 1)*(s 13)))+((s 2)*(s 12)))+((s 3)*(s 11)))+((s 4)*(s 10)))+((s 5)*(s 9)))+((s 6)*(s 8)))+((s 7)*(s 7)))+((s 8)*(s 6)))+((s 9)*(s 5)))+((s 10)*(s 4)))+((s 11)*(s 3)))+((s 12)*(s 2)))+((s 13)*(s 1))))))=(s 14)
  s15 : (7*(((12*p.z^13)*(((0+(1*(T+(3*p.z^2))))+((12*(3*p.z))*(1+(2*p.z))))+((3*p.z^2)*1)))+(12*((((((((((((((0+((s 1)*(s 14)))+((s 2)*(s 13)))+((s 3)*(s 12)))+((s 4)*(s 11)))+((s 5)*(s 10)))+((s 6)*(s 9)))+((s 7)*(s 8)))+((s 8)*(s 7)))+((s 9)*(s 6)))+((s 10)*(s 5)))+((s 11)*(s 4)))+((s 12)*(s 3)))+((s 13)*(s 2)))+((s 14)*(s 1))))))=(s 15)
  s16 : (7*(((12*p.z^13)*((((0+(1*p.c))+((12*(3*p.z))*(T+(3*p.z^2))))+((3*p.z^2)*(1+(2*p.z))))+((12*p.z^3)*1)))+(12*(((((((((((((((0+((s 1)*(s 15)))+((s 2)*(s 14)))+((s 3)*(s 13)))+((s 4)*(s 12)))+((s 5)*(s 11)))+((s 6)*(s 10)))+((s 7)*(s 9)))+((s 8)*(s 8)))+((s 9)*(s 7)))+((s 10)*(s 6)))+((s 11)*(s 5)))+((s 12)*(s 4)))+((s 13)*(s 3)))+((s 14)*(s 2)))+((s 15)*(s 1))))))=(s 16)
  b1 : (7*((s 1)+(12*0)))=(b 1)
  b2 : (7*((s 2)+(12*(0+((b 1)*(b 1))))))=(b 2)
  b3 : (7*((s 3)+(12*((0+((b 1)*(b 2)))+((b 2)*(b 1))))))=(b 3)
  b4 : (7*((s 4)+(12*(((0+((b 1)*(b 3)))+((b 2)*(b 2)))+((b 3)*(b 1))))))=(b 4)
  b5 : (7*((s 5)+(12*((((0+((b 1)*(b 4)))+((b 2)*(b 3)))+((b 3)*(b 2)))+((b 4)*(b 1))))))=(b 5)
  b6 : (7*((s 6)+(12*(((((0+((b 1)*(b 5)))+((b 2)*(b 4)))+((b 3)*(b 3)))+((b 4)*(b 2)))+((b 5)*(b 1))))))=(b 6)
  b7 : (7*((s 7)+(12*((((((0+((b 1)*(b 6)))+((b 2)*(b 5)))+((b 3)*(b 4)))+((b 4)*(b 3)))+((b 5)*(b 2)))+((b 6)*(b 1))))))=(b 7)
  b8 : (7*((s 8)+(12*(((((((0+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1))))))=(b 8)
  l0 : (((((((((((((((0+((s 4)*(s 16)))+((s 5)*(s 15)))+((s 6)*(s 14)))+((s 7)*(s 13)))+((s 8)*(s 12)))+((s 9)*(s 11)))+((s 10)*(s 10)))+((s 11)*(s 9)))+((s 12)*(s 8)))+((s 13)*(s 7)))+((s 14)*(s 6)))+((s 15)*(s 5)))+((s 16)*(s 4)))+(12*((12*p.z^13)*((0+((3*p.z^2)*p.e))+((12*p.z^3)*p.d)))))+(12*0))=(l 0)
  l1 : ((((((((((((((0+((s 5)*(s 16)))+((s 6)*(s 15)))+((s 7)*(s 14)))+((s 8)*(s 13)))+((s 9)*(s 12)))+((s 10)*(s 11)))+((s 11)*(s 10)))+((s 12)*(s 9)))+((s 13)*(s 8)))+((s 14)*(s 7)))+((s 15)*(s 6)))+((s 16)*(s 5)))+(12*((12*p.z^13)*(0+((12*p.z^3)*p.e)))))+(12*(0+((b 1)*(l 0)))))=(l 1)
  l2 : (((((((((((((0+((s 6)*(s 16)))+((s 7)*(s 15)))+((s 8)*(s 14)))+((s 9)*(s 13)))+((s 10)*(s 12)))+((s 11)*(s 11)))+((s 12)*(s 10)))+((s 13)*(s 9)))+((s 14)*(s 8)))+((s 15)*(s 7)))+((s 16)*(s 6)))+(12*0))+(12*((0+((b 1)*(l 1)))+((b 2)*(l 0)))))=(l 2)
  l3 : ((((((((((((0+((s 7)*(s 16)))+((s 8)*(s 15)))+((s 9)*(s 14)))+((s 10)*(s 13)))+((s 11)*(s 12)))+((s 12)*(s 11)))+((s 13)*(s 10)))+((s 14)*(s 9)))+((s 15)*(s 8)))+((s 16)*(s 7)))+(12*0))+(12*(((0+((b 1)*(l 2)))+((b 2)*(l 1)))+((b 3)*(l 0)))))=(l 3)
  j9 : (((((((((0+((b 1)*(b 8)))+((b 2)*(b 7)))+((b 3)*(b 6)))+((b 4)*(b 5)))+((b 5)*(b 4)))+((b 6)*(b 3)))+((b 7)*(b 2)))+((b 8)*(b 1)))+(12*(s 9)))=(0:F)
  g18 : ((((((((((((((((0+((s 2)*(s 16)))+((s 3)*(s 15)))+((s 4)*(s 14)))+((s 5)*(s 13)))+((s 6)*(s 12)))+((s 7)*(s 11)))+((s 8)*(s 10)))+((s 9)*(s 9)))+((s 10)*(s 8)))+((s 11)*(s 7)))+((s 12)*(s 6)))+((s 13)*(s 5)))+((s 14)*(s 4)))+((s 15)*(s 3)))+((s 16)*(s 2)))+(12*((12*p.z^13)*((((0+(1*p.e))+((12*(3*p.z))*p.d))+((3*p.z^2)*p.c))+((12*p.z^3)*(T+(3*p.z^2)))))))=(0:F)
  g17 : (((((((((((((((((0+((s 1)*(s 16)))+((s 2)*(s 15)))+((s 3)*(s 14)))+((s 4)*(s 13)))+((s 5)*(s 12)))+((s 6)*(s 11)))+((s 7)*(s 10)))+((s 8)*(s 9)))+((s 9)*(s 8)))+((s 10)*(s 7)))+((s 11)*(s 6)))+((s 12)*(s 5)))+((s 13)*(s 4)))+((s 14)*(s 3)))+((s 15)*(s 2)))+((s 16)*(s 1)))+(12*((12*p.z^13)*((((0+(1*p.d))+((12*(3*p.z))*p.c))+((3*p.z^2)*(T+(3*p.z^2))))+((12*p.z^3)*(1+(2*p.z)))))))=(0:F)
  g19 : (((((((((((((((0+((s 3)*(s 16)))+((s 4)*(s 15)))+((s 5)*(s 14)))+((s 6)*(s 13)))+((s 7)*(s 12)))+((s 8)*(s 11)))+((s 9)*(s 10)))+((s 10)*(s 9)))+((s 11)*(s 8)))+((s 12)*(s 7)))+((s 13)*(s 6)))+((s 14)*(s 5)))+((s 15)*(s 4)))+((s 16)*(s 3)))+(12*(((12*p.z^13)*(((0+((12*(3*p.z))*p.e))+((3*p.z^2)*p.d))+((12*p.z^3)*p.c)))+(12*((2*p.g)*p.z^13)))))=(0:F)
  k21 : ((l 1)+(12*((7*(b 1))*(l 0))))=(0:F)
  k25 : (((((((((((0+((s 9)*(s 16)))+((s 10)*(s 15)))+((s 11)*(s 14)))+((s 12)*(s 13)))+((s 13)*(s 12)))+((s 14)*(s 11)))+((s 15)*(s 10)))+((s 16)*(s 9)))+(12*0))+(12*((((0+((b 2)*(l 3)))+((b 3)*(l 2)))+((b 4)*(l 1)))+((b 5)*(l 0)))))+(12*((b 1)*(((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*0))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0))))))))=(0:F)
lemma expansion (T : F) (p : Pt F) : output (T:F) p =
  C (0+(1*1)) * X^32 +
  C ((0+(1*(1+(2*p.z))))+((12*(3*p.z))*1)) * X^31 +
  C (((0+(1*(T+(3*p.z^2))))+((12*(3*p.z))*(1+(2*p.z))))+((3*p.z^2)*1)) * X^30 +
  C ((((0+(1*p.c))+((12*(3*p.z))*(T+(3*p.z^2))))+((3*p.z^2)*(1+(2*p.z))))+((12*p.z^3)*1)) * X^29 +
  C ((((0+(1*p.d))+((12*(3*p.z))*p.c))+((3*p.z^2)*(T+(3*p.z^2))))+((12*p.z^3)*(1+(2*p.z)))) * X^28 +
  C ((((0+(1*p.e))+((12*(3*p.z))*p.d))+((3*p.z^2)*p.c))+((12*p.z^3)*(T+(3*p.z^2)))) * X^27 +
  C ((((0+((12*(3*p.z))*p.e))+((3*p.z^2)*p.d))+((12*p.z^3)*p.c))+p.g) * X^26 +
  C ((0+((3*p.z^2)*p.e))+((12*p.z^3)*p.d)) * X^25 +
  C (0+((12*p.z^3)*p.e)) * X^24 +
  C ((12*p.z^13)*(0+(1*1))) * X^19 +
  C ((12*p.z^13)*((0+(1*(1+(2*p.z))))+((12*(3*p.z))*1))) * X^18 +
  C ((12*p.z^13)*(((0+(1*(T+(3*p.z^2))))+((12*(3*p.z))*(1+(2*p.z))))+((3*p.z^2)*1))) * X^17 +
  C ((12*p.z^13)*((((0+(1*p.c))+((12*(3*p.z))*(T+(3*p.z^2))))+((3*p.z^2)*(1+(2*p.z))))+((12*p.z^3)*1))) * X^16 +
  C ((12*p.z^13)*((((0+(1*p.d))+((12*(3*p.z))*p.c))+((3*p.z^2)*(T+(3*p.z^2))))+((12*p.z^3)*(1+(2*p.z))))) * X^15 +
  C ((12*p.z^13)*((((0+(1*p.e))+((12*(3*p.z))*p.d))+((3*p.z^2)*p.c))+((12*p.z^3)*(T+(3*p.z^2))))) * X^14 +
  C (((12*p.z^13)*(((0+((12*(3*p.z))*p.e))+((3*p.z^2)*p.d))+((12*p.z^3)*p.c)))+(12*((2*p.g)*p.z^13))) * X^13 +
  C ((12*p.z^13)*((0+((3*p.z^2)*p.e))+((12*p.z^3)*p.d))) * X^12 +
  C ((12*p.z^13)*(0+((12*p.z^3)*p.e))) * X^11 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h : (X-C p.z)^16 = (X^13-C (p.z^13))*(X-C p.z)^3 := by
    rw [show 16=13+3 by decide,pow_add,sub_pow_char (p:=13),map_pow]
  rw [output,h,quintic]
  simp only [neg12,map_add,map_mul,map_one,map_zero,map_neg,map_ofNat,map_pow]
  ring

lemma cmul (f g : F[X]) (i : ℕ) :
    (f*g).coeff i = ∑ j ∈ Finset.range (i+1), f.coeff j * g.coeff (i-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f.coeff j*g.coeff k) i]

theorem equations {T : F} {p : Pt F} {S U L E : F[X]}
    (h : Six (output (T:F) p) S U L E) :
    Eqns T p (fun i => S.coeff (16-i)) (fun i => U.coeff (8-i)) (fun i => L.coeff (4-i)) := by
  have S17 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 17))
  have S18 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 18))
  have S19 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 19))
  have S20 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 20))
  have S21 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 21))
  have S22 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 22))
  have S23 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 23))
  have S24 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 24))
  have S25 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 25))
  have S26 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 26))
  have S27 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 27))
  have S28 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 28))
  have S29 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 29))
  have S30 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 30))
  have S31 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 31))
  have S32 := coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt (by decide : 16 < 32))
  have U9 := coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt (by decide : 8 < 9))
  have U10 := coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt (by decide : 8 < 10))
  have U11 := coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt (by decide : 8 < 11))
  have U12 := coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt (by decide : 8 < 12))
  have U13 := coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt (by decide : 8 < 13))
  have U14 := coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt (by decide : 8 < 14))
  have U15 := coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt (by decide : 8 < 15))
  have U16 := coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt (by decide : 8 < 16))
  have L5 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 5))
  have L6 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 6))
  have L7 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 7))
  have L8 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 8))
  have L9 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 9))
  have L10 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 10))
  have L11 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 11))
  have L12 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 12))
  have E9 := coeff_eq_zero_of_natDegree_lt (h.degE.trans_lt (by decide : 8 < 9))
  have E10 := coeff_eq_zero_of_natDegree_lt (h.degE.trans_lt (by decide : 8 < 10))
  have E11 := coeff_eq_zero_of_natDegree_lt (h.degE.trans_lt (by decide : 8 < 11))
  have E12 := coeff_eq_zero_of_natDegree_lt (h.degE.trans_lt (by decide : 8 < 12))
  have p1 : (output (T:F) p).coeff 31 = ((0+(1*(1+(2*p.z))))+((12*(3*p.z))*1)) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p2 : (output (T:F) p).coeff 30 = (((0+(1*(T+(3*p.z^2))))+((12*(3*p.z))*(1+(2*p.z))))+((3*p.z^2)*1)) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p3 : (output (T:F) p).coeff 29 = ((((0+(1*p.c))+((12*(3*p.z))*(T+(3*p.z^2))))+((3*p.z^2)*(1+(2*p.z))))+((12*p.z^3)*1)) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p4 : (output (T:F) p).coeff 28 = ((((0+(1*p.d))+((12*(3*p.z))*p.c))+((3*p.z^2)*(T+(3*p.z^2))))+((12*p.z^3)*(1+(2*p.z)))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p5 : (output (T:F) p).coeff 27 = ((((0+(1*p.e))+((12*(3*p.z))*p.d))+((3*p.z^2)*p.c))+((12*p.z^3)*(T+(3*p.z^2)))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p6 : (output (T:F) p).coeff 26 = ((((0+((12*(3*p.z))*p.e))+((3*p.z^2)*p.d))+((12*p.z^3)*p.c))+p.g) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p7 : (output (T:F) p).coeff 25 = ((0+((3*p.z^2)*p.e))+((12*p.z^3)*p.d)) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p8 : (output (T:F) p).coeff 24 = (0+((12*p.z^3)*p.e)) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p9 : (output (T:F) p).coeff 23 = 0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p10 : (output (T:F) p).coeff 22 = 0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p11 : (output (T:F) p).coeff 21 = 0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p12 : (output (T:F) p).coeff 20 = 0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p13 : (output (T:F) p).coeff 19 = ((12*p.z^13)*(0+(1*1))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p14 : (output (T:F) p).coeff 18 = ((12*p.z^13)*((0+(1*(1+(2*p.z))))+((12*(3*p.z))*1))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p15 : (output (T:F) p).coeff 17 = ((12*p.z^13)*(((0+(1*(T+(3*p.z^2))))+((12*(3*p.z))*(1+(2*p.z))))+((3*p.z^2)*1))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p16 : (output (T:F) p).coeff 16 = ((12*p.z^13)*((((0+(1*p.c))+((12*(3*p.z))*(T+(3*p.z^2))))+((3*p.z^2)*(1+(2*p.z))))+((12*p.z^3)*1))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p17 : (output (T:F) p).coeff 15 = ((12*p.z^13)*((((0+(1*p.d))+((12*(3*p.z))*p.c))+((3*p.z^2)*(T+(3*p.z^2))))+((12*p.z^3)*(1+(2*p.z))))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p18 : (output (T:F) p).coeff 14 = ((12*p.z^13)*((((0+(1*p.e))+((12*(3*p.z))*p.d))+((3*p.z^2)*p.c))+((12*p.z^3)*(T+(3*p.z^2))))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p19 : (output (T:F) p).coeff 13 = (((12*p.z^13)*(((0+((12*(3*p.z))*p.e))+((3*p.z^2)*p.d))+((12*p.z^3)*p.c)))+(12*((2*p.g)*p.z^13))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p20 : (output (T:F) p).coeff 12 = ((12*p.z^13)*((0+((3*p.z^2)*p.e))+((12*p.z^3)*p.d))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p21 : (output (T:F) p).coeff 11 = ((12*p.z^13)*(0+((12*p.z^3)*p.e))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p22 : (output (T:F) p).coeff 10 = 0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p23 : (output (T:F) p).coeff 9 = 0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p24 : (output (T:F) p).coeff 8 = 0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p25 : (output (T:F) p).coeff 7 = 0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have G1 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 31))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p1,S17,S18,S19,S20,S21,S22,S23,S24,S25,S26,S27,S28,S29,S30,S31] at G1
  have G2 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 30))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p2,S17,S18,S19,S20,S21,S22,S23,S24,S25,S26,S27,S28,S29,S30] at G2
  have G3 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 29))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p3,S17,S18,S19,S20,S21,S22,S23,S24,S25,S26,S27,S28,S29] at G3
  have G4 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 28))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p4,S17,S18,S19,S20,S21,S22,S23,S24,S25,S26,S27,S28] at G4
  have G5 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 27))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p5,S17,S18,S19,S20,S21,S22,S23,S24,S25,S26,S27] at G5
  have G6 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 26))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p6,S17,S18,S19,S20,S21,S22,S23,S24,S25,S26] at G6
  have G7 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 25))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p7,S17,S18,S19,S20,S21,S22,S23,S24,S25] at G7
  have G8 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 24))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p8,S17,S18,S19,S20,S21,S22,S23,S24] at G8
  have G9 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 23))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p9,S17,S18,S19,S20,S21,S22,S23] at G9
  have G10 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 22))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p10,S17,S18,S19,S20,S21,S22] at G10
  have G11 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 21))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p11,S17,S18,S19,S20,S21] at G11
  have G12 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 20))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p12,S17,S18,S19,S20] at G12
  have G13 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 19))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p13,S17,S18,S19] at G13
  have G14 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 18))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p14,S17,S18] at G14
  have G15 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 17))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p15,S17] at G15
  have G16 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 16))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p16] at G16
  have G17 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 15))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p17] at G17
  have G18 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 14))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p18] at G18
  have G19 := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12 < 13))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p19] at G19
  have G20 := congrArg (fun f : F[X] => f.coeff 12) h.quotient
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p20,h.topB,h.zeroL,U9,U10,U11,U12,L5,L6,L7,L8,L9,L10,L11,L12,E9,E10,E11,E12] at G20
  have G21 := congrArg (fun f : F[X] => f.coeff 11) h.quotient
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p21,h.topB,h.zeroL,U9,U10,U11,L5,L6,L7,L8,L9,L10,L11,E9,E10,E11] at G21
  have G22 := congrArg (fun f : F[X] => f.coeff 10) h.quotient
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p22,h.topB,h.zeroL,U9,U10,L5,L6,L7,L8,L9,L10,E9,E10] at G22
  have G23 := congrArg (fun f : F[X] => f.coeff 9) h.quotient
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p23,h.topB,h.zeroL,U9,L5,L6,L7,L8,L9,E9] at G23
  have G24 := congrArg (fun f : F[X] => f.coeff 8) h.quotient
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p24,h.topB,h.zeroL,L5,L6,L7,L8] at G24
  have G25 := congrArg (fun f : F[X] => f.coeff 7) h.quotient
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topS,p25,h.topB,h.zeroL,L5,L6,L7] at G25
  have J1 := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide : 6 < 15))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topB,U9,U10,U11,U12,U13,U14,U15] at J1
  have J2 := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide : 6 < 14))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topB,U9,U10,U11,U12,U13,U14] at J2
  have J3 := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide : 6 < 13))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topB,U9,U10,U11,U12,U13] at J3
  have J4 := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide : 6 < 12))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topB,U9,U10,U11,U12] at J4
  have J5 := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide : 6 < 11))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topB,U9,U10,U11] at J5
  have J6 := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide : 6 < 10))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topB,U9,U10] at J6
  have J7 := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide : 6 < 9))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topB,U9] at J7
  have J8 := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide : 6 < 8))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topB] at J8
  have J9 := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide : 6 < 7))
  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,h.topB] at J9
  constructor
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G1 ⊢
    linear_combination G1
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G2 ⊢
    linear_combination G2
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G3 ⊢
    linear_combination G3
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G4 ⊢
    linear_combination G4
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G5 ⊢
    linear_combination G5
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G6 ⊢
    linear_combination G6
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G7 ⊢
    linear_combination G7
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G8 ⊢
    linear_combination G8
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G9 ⊢
    linear_combination G9
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G10 ⊢
    linear_combination G10
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G11 ⊢
    linear_combination G11
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G12 ⊢
    linear_combination G12
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G13 ⊢
    linear_combination G13
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G14 ⊢
    linear_combination G14
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G15 ⊢
    linear_combination G15
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at G16 ⊢
    linear_combination G16
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at J1 ⊢
    linear_combination J1
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at J2 ⊢
    linear_combination J2
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at J3 ⊢
    linear_combination J3
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at J4 ⊢
    linear_combination J4
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at J5 ⊢
    linear_combination J5
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at J6 ⊢
    linear_combination J6
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at J7 ⊢
    linear_combination J7
  · apply half
    norm_num only [Nat.reduceSub]
    try simp only [neg12] at J8 ⊢
    linear_combination J8
  · norm_num only [Nat.reduceSub]
    try simp only [neg12] at G20 ⊢
    linear_combination G20
  · norm_num only [Nat.reduceSub]
    try simp only [neg12] at G21 ⊢
    linear_combination G21
  · norm_num only [Nat.reduceSub]
    try simp only [neg12] at G22 ⊢
    linear_combination G22
  · norm_num only [Nat.reduceSub]
    try simp only [neg12] at G23 ⊢
    linear_combination G23
  · norm_num only [Nat.reduceSub]
    try simp only [neg12] at J9 ⊢
    linear_combination J9
  · norm_num only [Nat.reduceSub]
    try simp only [neg12] at G18 ⊢
    linear_combination G18
  · norm_num only [Nat.reduceSub]
    try simp only [neg12] at G17 ⊢
    linear_combination G17
  · norm_num only [Nat.reduceSub]
    try simp only [neg12] at G19 ⊢
    linear_combination G19
  · norm_num only [Nat.reduceSub]
    have hh := half h.skewL
    simp only [neg12]
    linear_combination -hh
  · norm_num only [Nat.reduceSub]
    try simp only [neg12] at G24 G25 ⊢
    linear_combination G25 - U.coeff 7 * G24 + h.skewE
structure Last (s b l : ℕ → F) (u v : F) : Prop where
  r0 : (((((((((0+((b 2)*(b 8)))+((b 3)*(b 7)))+((b 4)*(b 6)))+((b 5)*(b 5)))+((b 6)*(b 4)))+((b 7)*(b 3)))+((b 8)*(b 2)))+(12*(s 10)))+(12*(((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8)))*(b 2))))*u^2+(12*(2*(((((((((0+((s 10)*(s 16)))+((s 11)*(s 15)))+((s 12)*(s 14)))+((s 13)*(s 13)))+((s 14)*(s 12)))+((s 15)*(s 11)))+((s 16)*(s 10)))+(12*((((0+((b 3)*(l 3)))+((b 4)*(l 2)))+((b 5)*(l 1)))+((b 6)*(l 0)))))+(12*(((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0)))))*(b 2))))))*u*v+((((0+((l 0)*(l 2)))+((l 1)*(l 1)))+((l 2)*(l 0)))+(12*((0+((l 0)*(l 0)))*(b 2))))*v^2=0
  r1 : ((((((((0+((b 3)*(b 8)))+((b 4)*(b 7)))+((b 5)*(b 6)))+((b 6)*(b 5)))+((b 7)*(b 4)))+((b 8)*(b 3)))+(12*(s 11)))+(12*(((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8)))*(b 3))))*u^2+(12*(2*((((((((0+((s 11)*(s 16)))+((s 12)*(s 15)))+((s 13)*(s 14)))+((s 14)*(s 13)))+((s 15)*(s 12)))+((s 16)*(s 11)))+(12*((((0+((b 4)*(l 3)))+((b 5)*(l 2)))+((b 6)*(l 1)))+((b 7)*(l 0)))))+(12*(((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0)))))*(b 3))))))*u*v+(((((0+((l 0)*(l 3)))+((l 1)*(l 2)))+((l 2)*(l 1)))+((l 3)*(l 0)))+(12*((0+((l 0)*(l 0)))*(b 3))))*v^2=0
  r2 : ((2*((((((0+((b 5)*(b 8)))+((b 6)*(b 7)))+((b 7)*(b 6)))+((b 8)*(b 5)))+(12*(s 13)))+(12*(((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8)))*(b 5)))))+(12*((b 1)*(((((((0+((b 4)*(b 8)))+((b 5)*(b 7)))+((b 6)*(b 6)))+((b 7)*(b 5)))+((b 8)*(b 4)))+(12*(s 12)))+(12*(((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8)))*(b 4)))))))*u^2+(12*(2*((2*((((((0+((s 13)*(s 16)))+((s 14)*(s 15)))+((s 15)*(s 14)))+((s 16)*(s 13)))+(12*(((0+((b 6)*(l 3)))+((b 7)*(l 2)))+((b 8)*(l 1)))))+(12*(((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0)))))*(b 5)))))+(12*((b 1)*(((((((0+((s 12)*(s 16)))+((s 13)*(s 15)))+((s 14)*(s 14)))+((s 15)*(s 13)))+((s 16)*(s 12)))+(12*((((0+((b 5)*(l 3)))+((b 6)*(l 2)))+((b 7)*(l 1)))+((b 8)*(l 0)))))+(12*(((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0)))))*(b 4)))))))))*u*v+((2*(((0+((l 2)*(l 3)))+((l 3)*(l 2)))+(12*((0+((l 0)*(l 0)))*(b 5)))))+(12*((b 1)*((((0+((l 1)*(l 3)))+((l 2)*(l 2)))+((l 3)*(l 1)))+(12*((0+((l 0)*(l 0)))*(b 4)))))))*v^2=0

theorem last {T : F} {p : Pt F} {S U L E : F[X]}
    (h : FullRows (output T p) S U L E) :
    ∃ u v, (u≠0 ∨ v≠0) ∧ Last (fun i => S.coeff (16-i)) (fun i => U.coeff (8-i))
        (fun i => L.coeff (4-i)) u v := by
  obtain ⟨u,v,hu,hv⟩ := h.root
  unfold LastRoot at hv
  have h6 := coeff_eq_zero_of_natDegree_lt (hv.deg.trans_lt (by decide : 4<6))
  have h5 := coeff_eq_zero_of_natDegree_lt (hv.deg.trans_lt (by decide : 4<5))
  have h3 := hv.skew
  refine ⟨u,v,hu,?_⟩
  have lz5 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 5))
  have lz6 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 6))
  have lz7 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 7))
  have lz8 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 8))
  have ep3 : (output T p).coeff 3=0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have e3 : E.coeff 3 = (S*S).coeff 3 - (U*L).coeff 3 := by
    have hh := congrArg (fun R : F[X] => R.coeff 3) h.quotient
    simp only [coeff_sub,coeff_add,ep3,sq] at hh
    linear_combination -hh
  have ep4 : (output T p).coeff 4=0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have e4 : E.coeff 4 = (S*S).coeff 4 - (U*L).coeff 4 := by
    have hh := congrArg (fun R : F[X] => R.coeff 4) h.quotient
    simp only [coeff_sub,coeff_add,ep4,sq] at hh
    linear_combination -hh
  have ep5 : (output T p).coeff 5=0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have e5 : E.coeff 5 = (S*S).coeff 5 - (U*L).coeff 5 := by
    have hh := congrArg (fun R : F[X] => R.coeff 5) h.quotient
    simp only [coeff_sub,coeff_add,ep5,sq] at hh
    linear_combination -hh
  have ep6 : (output T p).coeff 6=0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have e6 : E.coeff 6 = (S*S).coeff 6 - (U*L).coeff 6 := by
    have hh := congrArg (fun R : F[X] => R.coeff 6) h.quotient
    simp only [coeff_sub,coeff_add,ep6,sq] at hh
    linear_combination -hh
  have ep8 : (output T p).coeff 8=0 := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have e8 : E.coeff 8 = (S*S).coeff 8 - (U*L).coeff 8 := by
    have hh := congrArg (fun R : F[X] => R.coeff 8) h.quotient
    simp only [coeff_sub,coeff_add,ep8,sq] at hh
    linear_combination -hh
  constructor
  · simp only [rem8,lastForm,coeff_sub,coeff_add,coeff_C_mul,e3,e4,e5,e6,e8] at h6
    norm_num [sq,cmul,Finset.sum_range_succ,h.topS,h.topB,h.zeroL,lz5,lz6,lz7,lz8] at h6
    simp only [Nat.reduceSub,neg12]
    linear_combination h6
  · simp only [rem8,lastForm,coeff_sub,coeff_add,coeff_C_mul,e3,e4,e5,e6,e8] at h5
    norm_num [sq,cmul,Finset.sum_range_succ,h.topS,h.topB,h.zeroL,lz5,lz6,lz7,lz8] at h5
    simp only [Nat.reduceSub,neg12]
    linear_combination h5
  · simp only [rem8,lastForm,coeff_sub,coeff_add,coeff_C_mul,e3,e4,e5,e6,e8] at h3
    norm_num [sq,cmul,Finset.sum_range_succ,h.topS,h.topB,h.zeroL,lz5,lz6,lz7,lz8] at h3
    simp only [Nat.reduceSub,neg12]
    linear_combination h3
end MF01.Fibre.General
