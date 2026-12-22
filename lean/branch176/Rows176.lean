import System176
import NLA.MF01.LastNine
import Mathlib.Tactic.LinearCombination
open Polynomial
namespace MF01.Fibre
variable {F : Type*} [Field F] [CharP F 13]
set_option maxHeartbeats 26000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable def quintic (a b c d e : F) : F[X] :=
  X^5+C a*X^4+C b*X^3+C c*X^2+C d*X+C e
noncomputable def output (T : F) (p : Pt F) : F[X] :=
  X^11*(X-C p.z)^16*quintic (1+2*p.z) (T+3*p.z^2) p.c p.d p.e +
    C p.g*(X^26-C (2*p.z^13)*X^13)
lemma neg12 : (12:F) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have hz := CharP.cast_eq_zero F 13
  norm_num at hz ⊢
  exact hz
lemma half {x y : F} (h : 2*y=x) : 7*x=y := by
  rw [← h,← mul_assoc,show (7:F)*2=1 by
    have hn := neg12 (F:=F)
    linear_combination hn,one_mul]

lemma expansion (T : ℕ) (p : Pt F) : output (T:F) p =
  C (0+(1*1)) * X^32 +
  C ((0+(1*(1+(2*p.z))))+((12*(3*p.z))*1)) * X^31 +
  C (((0+(1*((↑T : F)+(3*p.z^2))))+((12*(3*p.z))*(1+(2*p.z))))+((3*p.z^2)*1)) * X^30 +
  C ((((0+(1*p.c))+((12*(3*p.z))*((↑T : F)+(3*p.z^2))))+((3*p.z^2)*(1+(2*p.z))))+((12*p.z^3)*1)) * X^29 +
  C ((((0+(1*p.d))+((12*(3*p.z))*p.c))+((3*p.z^2)*((↑T : F)+(3*p.z^2))))+((12*p.z^3)*(1+(2*p.z)))) * X^28 +
  C ((((0+(1*p.e))+((12*(3*p.z))*p.d))+((3*p.z^2)*p.c))+((12*p.z^3)*((↑T : F)+(3*p.z^2)))) * X^27 +
  C ((((0+((12*(3*p.z))*p.e))+((3*p.z^2)*p.d))+((12*p.z^3)*p.c))+p.g) * X^26 +
  C ((0+((3*p.z^2)*p.e))+((12*p.z^3)*p.d)) * X^25 +
  C (0+((12*p.z^3)*p.e)) * X^24 +
  C ((12*p.z^13)*(0+(1*1))) * X^19 +
  C ((12*p.z^13)*((0+(1*(1+(2*p.z))))+((12*(3*p.z))*1))) * X^18 +
  C ((12*p.z^13)*(((0+(1*((↑T : F)+(3*p.z^2))))+((12*(3*p.z))*(1+(2*p.z))))+((3*p.z^2)*1))) * X^17 +
  C ((12*p.z^13)*((((0+(1*p.c))+((12*(3*p.z))*((↑T : F)+(3*p.z^2))))+((3*p.z^2)*(1+(2*p.z))))+((12*p.z^3)*1))) * X^16 +
  C ((12*p.z^13)*((((0+(1*p.d))+((12*(3*p.z))*p.c))+((3*p.z^2)*((↑T : F)+(3*p.z^2))))+((12*p.z^3)*(1+(2*p.z))))) * X^15 +
  C ((12*p.z^13)*((((0+(1*p.e))+((12*(3*p.z))*p.d))+((3*p.z^2)*p.c))+((12*p.z^3)*((↑T : F)+(3*p.z^2))))) * X^14 +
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

theorem equations {T : ℕ} {p : Pt F} {S U L E : F[X]}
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
  have p2 : (output (T:F) p).coeff 30 = (((0+(1*((↑T : F)+(3*p.z^2))))+((12*(3*p.z))*(1+(2*p.z))))+((3*p.z^2)*1)) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p3 : (output (T:F) p).coeff 29 = ((((0+(1*p.c))+((12*(3*p.z))*((↑T : F)+(3*p.z^2))))+((3*p.z^2)*(1+(2*p.z))))+((12*p.z^3)*1)) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p4 : (output (T:F) p).coeff 28 = ((((0+(1*p.d))+((12*(3*p.z))*p.c))+((3*p.z^2)*((↑T : F)+(3*p.z^2))))+((12*p.z^3)*(1+(2*p.z)))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p5 : (output (T:F) p).coeff 27 = ((((0+(1*p.e))+((12*(3*p.z))*p.d))+((3*p.z^2)*p.c))+((12*p.z^3)*((↑T : F)+(3*p.z^2)))) := by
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
  have p15 : (output (T:F) p).coeff 17 = ((12*p.z^13)*(((0+(1*((↑T : F)+(3*p.z^2))))+((12*(3*p.z))*(1+(2*p.z))))+((3*p.z^2)*1))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p16 : (output (T:F) p).coeff 16 = ((12*p.z^13)*((((0+(1*p.c))+((12*(3*p.z))*((↑T : F)+(3*p.z^2))))+((3*p.z^2)*(1+(2*p.z))))+((12*p.z^3)*1))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p17 : (output (T:F) p).coeff 15 = ((12*p.z^13)*((((0+(1*p.d))+((12*(3*p.z))*p.c))+((3*p.z^2)*((↑T : F)+(3*p.z^2))))+((12*p.z^3)*(1+(2*p.z))))) := by
    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have p18 : (output (T:F) p).coeff 14 = ((12*p.z^13)*((((0+(1*p.e))+((12*(3*p.z))*p.d))+((3*p.z^2)*p.c))+((12*p.z^3)*((↑T : F)+(3*p.z^2))))) := by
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
end MF01.Fibre
