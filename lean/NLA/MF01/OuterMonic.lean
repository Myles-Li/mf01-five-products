import NLA.MF01.OuterData

/-! Monic interpolation works over rings with zero divisors.
Witnesses are exact, with all degree bounds obtained before using
the three linear conditions. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Outer
open Digits13 Digits13.Taylor

variable {R : Type*} [CommRing R] [Nontrivial R]
variable {t e u f g : R} {B J A L E H P Q : R[X]}

omit [Nontrivial R] in
lemma mono_plus {n : ℕ} (hp : P.Monic) (hn : P.natDegree=n)
    (hq : Q.natDegree<n) : (P+Q).Monic ∧ (P+Q).natDegree=n := by
  rw [← hn] at hq
  exact ⟨hp.add_of_left (degree_lt_degree hq),(natDegree_add_eq_left_of_natDegree_lt hq).trans hn⟩

lemma mono8 (e : R) : (r8 e).Monic ∧ (r8 e).natDegree=8 := by
  have h : (X-1:R[X]).Monic := by simpa using monic_X_sub_C (1:R)
  have n : (X-1:R[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:R)
  rw [r8,add_sub_assoc]
  apply mono_plus (h.pow 8) (by rw [h.natDegree_pow,n,mul_one])
  compute_degree;decide

lemma mono4 (e : R) : (r4 e).Monic ∧ (r4 e).natDegree=4 := by
  have h : (X-1:R[X]).Monic := by simpa using monic_X_sub_C (1:R)
  have n : (X-1:R[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:R)
  rw [r4,add_assoc]
  apply mono_plus (h.pow 4) (by rw [h.natDegree_pow,n,mul_one])
  compute_degree;decide

lemma System.monicB (h : System t e u f g B J A L E) :
    B.Monic ∧ B.natDegree=8 := by
  obtain ⟨hm,hn⟩ := mono4 e
  rw [h.octic]
  refine ⟨((monic_X.pow 3).mul hm).mul (monic_X_add_C t),?_⟩
  rw [((monic_X.pow 3).mul hm).natDegree_mul (monic_X_add_C t),
    (monic_X.pow 3).natDegree_mul hm,natDegree_X_pow,hn,natDegree_X_add_C]

omit [Nontrivial R] in
lemma agree {n : ℕ} (hm : H.Monic) (hn : n<H.natDegree)
    (hp : P.natDegree≤n) (hq : Q.natDegree≤n) (hd : H∣P-Q) : P=Q := by
  obtain ⟨W,he⟩ := hd
  by_cases h0 : W=0
  · exact sub_eq_zero.mp (by rw [he,h0,mul_zero])
  have hi := (natDegree_sub_le P Q).trans (max_le hp hq)
  rw [he,hm.natDegree_mul' h0] at hi
  omega

omit [Nontrivial R] in
lemma recover_split (hm : B.Monic) (hn : B.natDegree=8)
    (hE : E.natDegree≤8) (hQ : Q.natDegree≤8)
    (hl : L.coeff 0=0) (hp : P.coeff 0=0)
    (he : B*L+E=B*P+Q) : L=P ∧ E=Q := by
  have hc : L=P := by
    by_contra h
    have ht := (natDegree_sub_le Q E).trans (max_le hQ hE)
    rw [show Q-E=B*(L-P) by linear_combination -he,hm.natDegree_mul' (sub_ne_zero.mpr h),hn] at ht
    have hu := eq_C_of_natDegree_eq_zero (by omega : (L-P).natDegree=0)
    apply h
    apply sub_eq_zero.mp
    rw [hu,coeff_sub,hl,hp,sub_zero,map_zero]
  rw [hc] at he
  exact ⟨hc,add_left_cancel he⟩

variable [CharP R 13]
omit [Nontrivial R] in
lemma System.read_oct (h : System t e u f g B J A L E) : B=read t e octB := by
  have hh : (C e)^3=0 := by rw [← map_pow,h.cube_zero,map_zero]
  have he := oct_ok.eq (C t) X (C e) hh
  rw [h.octic,read,he]
  simp only [V4,Y,Z,r4,at3_add,at3_mul,at3_pow,at3_X₁,at3_X₂,at3_X₃,at3_sub,
    at3_one,at3_num _ _ _ 5]

lemma System.read_j (h : System t e u f g B J A L E) : J=read t e lowJ := by
  have hh : (C e)^3=0 := by rw [← map_pow,h.cube_zero,map_zero]
  have he := j_ok.eq (C t) X (C e) hh
  simp only [V4,Y,Z,S4,at3_add,at3_mul,at3_pow,at3_X₁,at3_X₂,at3_X₃,at3_sub,
    at3_one,at3_num _ _ _ 5,at3_num _ _ _ 11] at he
  change read t e lowJ+X^3*r4 e*read t e jDiv=X^6*(X+C t)^2*n4 e at he
  apply agree ((monic_X.pow 3).mul (mono4 e).1) _ h.degreeJ (read_bound _ _ _ (by decide))
  · convert dvd_add h.fourth (dvd_mul_right (X^3*r4 e) (read t e jDiv)) using 1
    linear_combination -he
  rw [(monic_X.pow 3).natDegree_mul (mono4 e).1,natDegree_X_pow,(mono4 e).2]
  decide

end MF01.LastGate.ContactLift.Outer
