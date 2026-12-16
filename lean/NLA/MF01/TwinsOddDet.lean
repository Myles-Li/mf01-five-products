import NLA.MF01.TwinsOddSystem

/-! Use a single determinant to compute the lower cubic from the two odd rows.
The factors of two are kept until the final division. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


noncomputable def oddDet (P : R[X]) := odd55 P*odd77 P-odd57 P*odd75 P
noncomputable def oddNum (P U : R[X]) := oddJ5 P U*odd77 P-oddJ7 P U*odd75 P
noncomputable def oddOther (P U : R[X]) := oddJ7 P U*odd55 P-oddJ5 P U*odd57 P

lemma odd_identity {P U : R[X]}
    (h5 : (P^2).coeff 5=2*(odd55 P*P.coeff 5+odd57 P*P.coeff 7))
    (h7 : (P^2).coeff 7=2*(odd75 P*P.coeff 5+odd77 P*P.coeff 7))
    (hj : (U^2-P).coeff 3=oddJ5 P U*P.coeff 5+oddJ7 P U*P.coeff 7) :
    2*oddDet P*(U^2-P).coeff 3=oddNum P U*(P^2).coeff 5+oddOther P U*(P^2).coeff 7 := by
  rw [h5,h7,hj,oddDet,oddNum,oddOther];ring

variable {F : Type*} [Field F] {b d : F} {P U : F[X]}

lemma Read.even_pair (h : Read P U (four 0 b 0 d) 0 0) :
    (P^2).coeff 4=2*P.coeff 4*P.coeff 0+(P.coeff 2)^2 ∧
    (U^2-P).coeff 2=2*U.coeff 2*U.coeff 0-P.coeff 2 := by
  obtain ⟨_,_,_,_,_,_,ha,hb,hc⟩ := h.even_rows
  simp only [sq P,sq U,coeff_sub,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.reduceSub,ha,hb,hc]
  constructor <;> ring

variable [CharP F 13]

lemma Read.even_six (h : Read P U (four 0 b 0 (6*b^2)) 0 0) :
    oddDet P=5*b^8 ∧ oddNum P U=11*b^5 ∧ (P^2).coeff 4=11*b^6 ∧ (U^2-P).coeff 2=6*b^3 := by
  obtain ⟨e1,e2,e3,e4,e5,e6,_⟩ := h.even_rows
  rw [h.even_pair.1,h.even_pair.2]
  simp only [oddDet,oddNum,odd55,odd57,odd75,odd77,oddJ5,oddJ7,e1,e2,e3,e4,e5,e6]
  have hp := Outer.thirteen (R:=F)
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination 3799*b^8*hp
  · linear_combination -605*b^5*hp
  · linear_combination 20108*b^6*hp
  linear_combination 139*b^3*hp

lemma Read.even_zero (h : Read P U (four 0 0 0 d) 0 0) :
    oddDet P=4*d^4 ∧ oddNum P U=0 ∧ (P^2).coeff 4=8*d^3 ∧ (U^2-P).coeff 2=0 := by
  obtain ⟨e1,e2,e3,e4,e5,e6,_⟩ := h.even_rows
  rw [h.even_pair.1,h.even_pair.2]
  simp only [oddDet,oddNum,odd55,odd57,odd75,odd77,oddJ5,oddJ7,e1,e2,e3,e4,e5,e6]
  have hp := Outer.thirteen (R:=F)
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination 60*d^4*hp
  · ring
  · linear_combination 22*d^3*hp
  ring

end MF01.LastGate.ContactLift.Ends.Twins
