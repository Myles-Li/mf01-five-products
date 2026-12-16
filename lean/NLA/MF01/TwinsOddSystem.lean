import NLA.MF01.TwinsEvenExpand

/-! The odd part of the octic satisfies an exact linear system over the
original ring. Even coefficients are kept as variables throughout. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


noncomputable def odd55 (P : R[X]) :=
  P.coeff 4*((P.coeff 6)^2-P.coeff 4)-P.coeff 2*P.coeff 6+P.coeff 0
noncomputable def odd57 (P : R[X]) :=
  P.coeff 4*(P.coeff 6*P.coeff 4-2*P.coeff 2)
noncomputable def odd75 (P : R[X]) :=
  P.coeff 6*((P.coeff 6)^2-2*P.coeff 4)+P.coeff 2
noncomputable def odd77 (P : R[X]) :=
  P.coeff 6*(P.coeff 6*P.coeff 4-P.coeff 2)-(P.coeff 4)^2+P.coeff 0
noncomputable def oddJ5 (P U : R[X]) := U.coeff 2+P.coeff 6
noncomputable def oddJ7 (P U : R[X]) := U.coeff 0-(U.coeff 2)^2+P.coeff 4

variable {P U : R[X]}

lemma odd_system (hd : P.natDegree≤8) (ht : P.coeff 8=1)
    (h9 : (P^2).coeff 9=0) (h11 : (P^2).coeff 11=0) :
    (P^2).coeff 5=2*(odd55 P*P.coeff 5+odd57 P*P.coeff 7) ∧
    (P^2).coeff 7=2*(odd75 P*P.coeff 5+odd77 P*P.coeff 7) := by
  have hz (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  simp only [sq P,conv_n] at h9 h11 ⊢
  norm_num [-mul_eq_zero,Finset.sum_range_succ,ht,hz 9 (by decide),hz 10 (by decide),
    hz 11 (by decide)] at h9 h11 ⊢
  unfold odd55 odd57 odd75 odd77
  constructor
  · linear_combination P.coeff 4*h9+(P.coeff 2-P.coeff 4*P.coeff 6)*h11
  linear_combination P.coeff 6*h9+(P.coeff 4-(P.coeff 6)^2)*h11

lemma odd_lower (h2 : IsUnit (2:R)) (hd : P.natDegree≤8) (ht : P.coeff 8=1)
    (h11 : (P^2).coeff 11=0) (hu : U.natDegree≤4) (ht' : U.coeff 4=1)
    (hs : (U^2-P).natDegree≤3) :
    (U^2-P).coeff 3=oddJ5 P U*P.coeff 5+oddJ7 P U*P.coeff 7 := by
  have h5 := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by decide : 3<5))
  have h7 := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by decide : 3<7))
  have hz (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  have hy (i : ℕ) (hi : 4 < i) := coeff_eq_zero_of_natDegree_lt (hu.trans_lt hi)
  simp only [sq,coeff_sub,conv_n] at h11 h5 h7 ⊢
  norm_num [-mul_eq_zero,Finset.sum_range_succ,ht,hz 9 (by decide),hz 10 (by decide),
    hz 11 (by decide),ht',hy 5 (by decide),hy 6 (by decide),hy 7 (by decide)] at h11 h5 h7 ⊢
  unfold oddJ5 oddJ7
  apply h2.mul_right_inj.mp
  linear_combination 2*U.coeff 2*h5+2*(U.coeff 0-(U.coeff 2)^2)*h7-h11

end MF01.LastGate.ContactLift.Ends.Twins
