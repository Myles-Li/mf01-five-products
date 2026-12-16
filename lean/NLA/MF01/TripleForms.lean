import NLA.MF01.TripleBinary

/-! A square output after local scaling has only two free high
coefficients. Extract their relations directly from the model. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F] {P Q W : F[X]} {d : F}

noncomputable def quad (a b : F) := X^2+C (2*a)*X+C (a^2+2*b)

lemma Model.row (h : Model P Q W d) (i : ℕ) (hi : 3 < i) : P.coeff i=
    ∑ j ∈ Finset.range (i+1), Q.coeff j*Q.coeff (i-j) := by
  have he := coeff_eq_zero_of_natDegree_lt (h.lower.trans_lt hi)
  rw [coeff_sub,sub_eq_zero,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => Q.coeff j*Q.coeff k)] at he
  exact he.symm

lemma Model.high (h : Model P Q W d) (hx : X^8∣P) :
    P=X^8*quad (Q.coeff 4) (Q.coeff 3) := by
  obtain ⟨H,hH⟩ := hx
  have hm : H.Monic := (monic_X.pow 8).of_mul_monic_left
    (by rw [← hH];exact monic_of_natDegree_le_of_coeff_eq_one 10 h.degP.le h.topP)
  have hn := h.degP
  rw [hH,(monic_X.pow 8).natDegree_mul hm,natDegree_X_pow] at hn
  have h2 := hm.coeff_natDegree
  rw [show H.natDegree=2 by omega] at h2
  have h8 := h.row 8 (by decide)
  have h9 := h.row 9 (by decide)
  have z6 := coeff_eq_zero_of_natDegree_lt (by rw [h.degQ];decide : Q.natDegree<6)
  have z7 := coeff_eq_zero_of_natDegree_lt (by rw [h.degQ];decide : Q.natDegree<7)
  have z8 := coeff_eq_zero_of_natDegree_lt (by rw [h.degQ];decide : Q.natDegree<8)
  have z9 := coeff_eq_zero_of_natDegree_lt (by rw [h.degQ];decide : Q.natDegree<9)
  simp only [hH,coeff_X_pow_mul _ 8 0,coeff_X_pow_mul _ 8 1,Finset.sum_range_succ,
    Finset.sum_range_zero,Nat.reduceSub,z6,z7,z8,z9,h.topQ] at h8 h9
  have hh := H.as_sum_range_C_mul_X_pow' (by omega : H.natDegree<3)
  rw [hH,hh,quad]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h8,h9,h2,map_add,map_mul,map_pow,
    map_one,map_zero,map_ofNat]
  ring

variable [CharP F 13]
lemma Model.forms (h : Model P Q W d) (hx : X^8∣P) :
    Shape (Q.coeff 4) (Q.coeff 3) ∧ ((Q^2-P).natDegree≤1 → Q.coeff 3=0) := by
  have hn : Q.coeff 4≠0 ∨ Q.coeff 3≠0 := by
    by_contra! ha
    apply h.nontrivial
    rw [h.high hx,quad,ha.1,ha.2]
    simp;ring
  have hz := X_pow_dvd_iff.mp hx
  have h4 := h.row 4 (by decide)
  have h5 := h.row 5 (by decide)
  have h6 := h.row 6 (by decide)
  have h7 := h.row 7 (by decide)
  have z6 := coeff_eq_zero_of_natDegree_lt (by rw [h.degQ];decide : Q.natDegree<6)
  have z7 := coeff_eq_zero_of_natDegree_lt (by rw [h.degQ];decide : Q.natDegree<7)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,z6,z7,h.topQ,
    hz 4 (by decide),hz 5 (by decide),hz 6 (by decide),hz 7 (by decide)] at h4 h5 h6 h7
  have hs := scalars (c:=Q.coeff 2) (e:=Q.coeff 1) (j:=Q.coeff 0)
    (by linear_combination -h7) (by linear_combination -h6)
    (by linear_combination -h5) (by linear_combination -h4) hn
  refine ⟨hs.1,fun hl => hs.2 ?_⟩
  have he := coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by decide : 1<3))
  rw [coeff_sub,hz 3 (by decide),sub_zero,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => Q.coeff j*Q.coeff k)] at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub] at he
  linear_combination he

end MF01.LastGate.ContactLift.Ends.Triple
