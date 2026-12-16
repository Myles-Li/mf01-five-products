import NLA.MF01.TwinsCenterOct

/-! Tangent rows in the original octic and quartic coefficients.
In the joint zero case, four lower rows give one extra octic row.
The desired cubic correction does not need the lower row at degree
three. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {x : F} {p q : F[X]}


noncomputable def pRow (x : F) (p : F[X]) (i : ℕ) :=
  2*(baseP x*p).coeff i

noncomputable def qRow (x : F) (p q : F[X]) (i : ℕ) :=
  2*(baseU x*q).coeff i-p.coeff i

lemma tangent_lower (h : q.natDegree≤3) (h3 : qRow x p q 3=0)
    (h5 : qRow x p q 5=0) (h6 : qRow x p q 6=0) (h7 : qRow x p q 7=0) :
    -p.coeff 3+6*x^2*p.coeff 5+x^3*p.coeff 6-34*x^4*p.coeff 7=0 := by
  have hz (i : ℕ) (hi : 3 < i) := coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)
  simp only [qRow,conv_n] at h3 h5 h6 h7
  norm_num [Finset.sum_range_succ,baseU,coeff_pack,hz 4 (by decide),hz 5 (by decide),
    hz 6 (by decide),hz 7 (by decide)] at h3 h5 h6 h7
  linear_combination h3-6*x^2*h5-x^3*h6+34*x^4*h7

set_option maxHeartbeats 700000 in
lemma tangent_target [CharP F 13] (h : q.natDegree≤3)
    (hp : p.natDegree≤7) (h7 : qRow x p q 7=0)
    (h5 : pRow x p 5=4*x^12) (h6 : pRow x p 6=0) (ht : pRow x p 7=0)
    (h8 : pRow x p 8=0) (h9 : pRow x p 9=0) :
    pRow x p 3-3*x^12*q.coeff 3=3*x^14 := by
  have hz (i : ℕ) (hi : 3 < i) := coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)
  have hu (i : ℕ) (hi : 7 < i) := coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)
  simp only [qRow,pRow,conv_n] at h7 h5 h6 ht h8 h9 ⊢
  norm_num [-mul_eq_zero,Finset.sum_range_succ,baseU,baseP,coeff_pack,hz 4 (by decide),hz 5 (by decide),
    hz 6 (by decide),hz 7 (by decide),hu 8 (by decide),hu 9 (by decide)] at h7 h5 h6 ht h8 h9 ⊢
  linear_combination 4*x^2*h5+2*x^3*h6+6*x^4*ht-4*x^5*h8-3*x^6*h9+5*x^12*h7+
    (x^14-4*x^7*p.coeff 2+2*x^10*p.coeff 5-x^12*p.coeff 7-x^12*q.coeff 3)*
    (Outer.thirteen (R:=F))

end MF01.LastGate.ContactLift.Ends.Twins
