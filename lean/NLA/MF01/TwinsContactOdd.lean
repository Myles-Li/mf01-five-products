import NLA.MF01.TwinsRegularEven

/-! An exact linear expression for the third residual coefficient in
terms of the fifth and seventh coefficients of the octic. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
section
variable {R : Type*} [CommRing R] {P U : R[X]}

noncomputable def valueOdd5 (P : R[X]) (h : R) :=
    8*(-P.coeff 0*P.coeff 6+P.coeff 2*((P.coeff 6)^2-P.coeff 4))-2*h
noncomputable def valueOdd7 (P U : R[X]) (x h : R) :=
    8*(-P.coeff 0*P.coeff 4+P.coeff 2*(P.coeff 6*P.coeff 4-P.coeff 2))-
      2*x+4*U.coeff 2*h-3*U.coeff 2*(P^2).coeff 6

lemma low_odd_parts (h2 : IsUnit (2:R)) (hd : P.natDegree≤8) (ht : P.coeff 8=1)
    (hu : U.natDegree≤4) (ha : U.coeff 4=1) (hs : (U^2-P).natDegree≤3)
    (h9 : (P^2).coeff 9=0) (h11 : (P^2).coeff 11=0) :
    P.coeff 3= -P.coeff 4*P.coeff 7-P.coeff 6*P.coeff 5 ∧
    P.coeff 1= -P.coeff 2*P.coeff 7-P.coeff 6*P.coeff 3-P.coeff 4*P.coeff 5 ∧
    2*U.coeff 3=P.coeff 7 ∧ 2*U.coeff 1=P.coeff 5-2*U.coeff 2*U.coeff 3 := by
  have hz (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  have hy (i : ℕ) (hi : 4 < i) := coeff_eq_zero_of_natDegree_lt (hu.trans_lt hi)
  have h5 := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by decide : 3<5))
  have h7 := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by decide : 3<7))
  simp only [sq P,sq U,coeff_sub,conv_n] at h9 h11 h7 h5
  norm_num [-mul_eq_zero,Finset.sum_range_succ,ht,ha,hz 9 (by decide),hz 10 (by decide),
    hz 11 (by decide),hy 5 (by decide),hy 6 (by decide),hy 7 (by decide)] at h9 h11 h7 h5
  refine ⟨?_,?_,?_,?_⟩
  · apply h2.mul_right_inj.mp;linear_combination h11
  · apply h2.mul_right_inj.mp;linear_combination h9
  · linear_combination h7
  linear_combination h5
end

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {S B A D P U W K M N T L : V[X]} {t x y a : V} {k : ℕ}
variable {s d : ResidueField V}

lemma contact_odd_linear [CharP (ResidueField V) 13]
    (hd : P.natDegree≤8) (hp : P.coeff 8=1) (hu : U.natDegree≤4) (ha : U.coeff 4=1)
    (hs : (U^2-P).natDegree≤3) (h9 : (P^2).coeff 9=0) (h11 : (P^2).coeff 11=0) :
    let R := uncorrected P U x y a
    4*R.coeff 3=valueOdd5 P a*P.coeff 5+valueOdd7 P U x a*P.coeff 7-
      2*U.coeff 2*oddResponse P U+4*U.coeff 2*R.coeff 5 := by
  obtain ⟨h3,h1,h7,h5⟩ := low_odd_parts (unit_two V (by decide : 2<13)) hd hp hu ha hs h9 h11
  have e3 : (U*mainThree x y a).coeff 3=U.coeff 3*x+U.coeff 2*y+U.coeff 1*a := by
    simp only [mainThree,mul_add,← mul_assoc U (C y),← mul_assoc U (C a),
      coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_X_pow _ 2 1]
  have hh : (P^2).coeff 3=2*P.coeff 0*P.coeff 3+2*P.coeff 1*P.coeff 2 := by
    simp only [sq P,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub];ring
  simp only [uncorrected,coeff_sub,e3,(main_rows x y a hu ha).1,hh,h1,h3,
    valueOdd5,valueOdd7,oddResponse,← h7]
  linear_combination -2*a*h5

end MF01.LastGate.ContactLift.Ends.Twins
