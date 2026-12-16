import NLA.MF01.TwinsParity

/-! Read the two cubic corrections from the earlier two-by-two system.
The octic and quartic equations are exact over the original ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


noncomputable def cubic5 (P : R[X]) :=
  P.coeff 2*((P.coeff 6)^2-P.coeff 4)-P.coeff 0*P.coeff 6

noncomputable def cubic7 (P : R[X]) :=
  P.coeff 2*(P.coeff 6*P.coeff 4-P.coeff 2)-P.coeff 0*P.coeff 4

noncomputable def cubicNum (P : R[X]) := cubic5 P*odd77 P-cubic7 P*odd75 P

lemma odd_cubic {P U : R[X]} (hd : P.natDegree≤8) (ht : P.coeff 8=1)
    (h9 : (P^2).coeff 9=0) (h11 : (P^2).coeff 11=0)
    (hu : U.natDegree≤4) (ht' : U.coeff 4=1) (hs : (U^2-P).natDegree≤3) :
    (P^2).coeff 3=2*(cubic5 P*P.coeff 5+cubic7 P*P.coeff 7) ∧
    2*U.coeff 3=P.coeff 7 := by
  have h7 := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by decide : 3<7))
  have hz (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  have hy (i : ℕ) (hi : 4 < i) := coeff_eq_zero_of_natDegree_lt (hu.trans_lt hi)
  simp only [sq,coeff_sub,conv_n] at h9 h11 h7 ⊢
  norm_num [-mul_eq_zero,Finset.sum_range_succ,ht,hz 9 (by decide),hz 10 (by decide),
    hz 11 (by decide),ht',hy 5 (by decide),hy 6 (by decide),hy 7 (by decide)] at h9 h11 h7 ⊢
  constructor
  · unfold cubic5 cubic7
    linear_combination P.coeff 2*h9+(P.coeff 0-P.coeff 2*P.coeff 6)*h11
  linear_combination h7

lemma cubic_identity {P U : R[X]} (h5 : (P^2).coeff 5=2*(odd55 P*P.coeff 5+odd57 P*P.coeff 7))
    (h7 : (P^2).coeff 7=2*(odd75 P*P.coeff 5+odd77 P*P.coeff 7))
    (h3 : (P^2).coeff 3=2*(cubic5 P*P.coeff 5+cubic7 P*P.coeff 7))
    (hu : 2*U.coeff 3=P.coeff 7) :
    oddDet P*(P^2).coeff 3=cubicNum P*(P^2).coeff 5+
      (cubic7 P*odd55 P-cubic5 P*odd57 P)*(P^2).coeff 7 ∧
    4*oddDet P*U.coeff 3= -odd75 P*(P^2).coeff 5+odd55 P*(P^2).coeff 7 := by
  rw [h5,h7,h3,oddDet,cubicNum]
  constructor
  · ring
  linear_combination 2*(odd55 P*odd77 P-odd57 P*odd75 P)*hu

variable {F : Type*} [Field F] [CharP F 13] {b : F} {P U : F[X]}

lemma Read.cubic_six (h : Read P U (four 0 b 0 (6*b^2)) 0 0) :
    cubicNum P=7*b^9 ∧ -odd75 P=5*b^3 ∧ (P^2).coeff 2=8*b^7 ∧ U.coeff 2=10*b := by
  obtain ⟨a,c,f,g,u,_,h1,_⟩ := h.even_rows
  have hp := Outer.thirteen (R:=F)
  refine ⟨?_,?_,?_,u⟩
  · simp only [cubicNum,cubic5,cubic7,odd77,odd75,a,c,f,g]
    linear_combination 700511*b^9*hp
  · simp only [odd75,a,c,f];linear_combination 19*b^3*hp
  rw [sq,conv_n]
  norm_num [Finset.sum_range_succ,h1,f,g]
  linear_combination 62742*b^7*hp

end MF01.LastGate.ContactLift.Ends.Twins
