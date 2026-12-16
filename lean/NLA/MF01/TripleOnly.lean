import NLA.MF01.TripleReduce

/-! A unique one-parameter family remains after the weighted tests.
No choice of a fifth root is necessary. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Triple
open Cert
variable {F : Type*} [Field F] {P Q W : F[X]} {d e : F}

noncomputable def tenth (e : F) := X^10+C (2*e)*X^5-C (2*e^2)
noncomputable def tail5 (e : F) := C (-(8*e^3))*X^5+C (4*e^4)

lemma tenth_square (e : F) : (tenth e)^2=X^20+C (4*e)*X^15+tail5 e := by
  simp only [tenth,tail5,map_mul,map_pow,map_neg,map_ofNat];ring

lemma tenth_diff (e : F) : (X^5+C e)^2-tenth e=C (3*e^2) := by
  simp only [tenth,map_mul,map_pow,map_ofNat];ring

lemma tenth_info (e : F) : (tenth e).Monic ∧ (tenth e).natDegree=10 := by
  have hn : (tenth e).natDegree≤10 := by unfold tenth;compute_degree
  have ht : (tenth e).coeff 10=1 := by
    rw [tenth,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C];norm_num
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 10 hn ht,
    natDegree_eq_of_le_of_coeff_ne_zero hn (ht.trans_ne one_ne_zero)⟩

lemma Model.recover [CharP F 13] (h : Model P Q W d) (hq : Q=X^5+C e) :
    P=tenth e ∧ C d*W=tail5 e := by
  obtain ⟨hm,hn⟩ := tenth_info e
  have hd : (P-tenth e).natDegree≤3 := by
    have he : P-tenth e=C (3*e^2)-(Q^2-P) := by rw [hq,← tenth_diff];ring
    rw [he]
    exact (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C];decide) h.lower)
  have hi : X^14∣(tenth e)^2-tail5 e := by
    rw [tenth_square,add_sub_cancel_right]
    exact dvd_add (pow_dvd_pow _ (by decide)) (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _)
  have hh : (P^2-(tenth e)^2).natDegree≤13 := by
    rw [sq_sub_sq]
    exact natDegree_mul_le_of_le (natDegree_add_le_of_degree_le h.degP.le hn.le) hd
  have ht : (C d*W-tail5 e).natDegree≤5 := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans h.maxW) (by unfold tail5;compute_degree))
  have hr : P^2-(tenth e)^2=C d*W-tail5 e := by
    apply Outer.agree (monic_X.pow 14) (by rw [natDegree_X_pow];decide) hh (ht.trans (by decide))
    convert dvd_sub h.gap hi using 1;ring
  have he : P=tenth e := by
    apply unique_part two_unit13 (monic_of_natDegree_le_of_coeff_eq_one 10 h.degP.le h.topP)
      h.degP hm hn
    rw [hr];exact ht.trans_lt (by decide)
  rw [he,sub_self] at hr
  exact ⟨he,sub_eq_zero.mp hr.symm⟩

structure Only (P Q W : F[X]) (d : F) : Prop where
  nonzero : Q.coeff 0≠0
  fifth : Q=X^5+C (Q.coeff 0)
  upper : P=tenth (Q.coeff 0)
  error : C d*W=tail5 (Q.coeff 0)

theorem Model.only [CharP F 13] (h : Model P Q W d) (hd : d≠0) : Only P Q W d := by
  have hv := prior_five h hd
  have hq : Q=X^5+C (Q.coeff 0) := by
    ext i
    rw [coeff_add,coeff_C,coeff_X_pow]
    by_cases hi : 5 < i
    · rw [coeff_eq_zero_of_natDegree_lt (h.degQ.le.trans_lt hi),if_neg (by omega),
        if_neg (by omega),zero_add]
    have h1 : Q.coeff 1=0 := hv .x4 (by decide)
    have h2 : Q.coeff 2=0 := hv .x3 (by decide)
    have h3 : Q.coeff 3=0 := hv .x2 (by decide)
    have h4 : Q.coeff 4=0 := hv .x1 (by decide)
    interval_cases i <;> simp [h.topQ,h1,h2,h3,h4]
  obtain ⟨hp,he⟩ := h.recover hq
  refine ⟨?_,hq,hp,he⟩
  intro hh
  apply h.nontrivial
  simpa [tenth,hh] using hp

end MF01.LastGate.ContactLift.Ends.Triple
