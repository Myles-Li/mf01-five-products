import NLA.MF01.JetUniqueness19

/-! Transfer of rows to the quotient and uniqueness of the residual
    triple when the two roots and the input agree. -/
open Polynomial
namespace MF01.JetRadix

variable {R T : Type*} [CommRing R] [CommRing T]
variable {P S B L G L' : R[X]} {v w : R}

lemma Rows.map (h : Rows 1 P S B L G v w) (f : R →+* T) :
    Rows 1 (P.map f) (S.map f) (B.map f) (L.map f) (G.map f) (f v) (f w) := by
  refine ⟨by rw [coeff_map,h.s0,map_one],by rw [coeff_map,h.b0,map_one],
    natDegree_map_le.trans h.degS,natDegree_map_le.trans h.degB,?_,?_,?_,?_⟩
  · intro i hi
    rw [← Polynomial.map_pow,coeff_map,h.sq i hi,← coeff_map]
    simp only [Polynomial.map_add,Polynomial.map_mul,map_X,Polynomial.map_one,map_one,Polynomial.map_pow]
  · intro i hi
    rw [← Polynomial.map_pow,coeff_map,h.fourth i hi,← coeff_map,Polynomial.map_mul,map_C,map_one]
  · simpa only [map_mul,map_ofNat,map_one,map_add,coeff_map] using congrArg f h.odd
  rw [coeff_map,h.last]

lemma high_shift (P : R[X]) {n i : ℕ} (hi : i<n) : (P*X^n).coeff i=0 :=
  X_pow_dvd_iff.mp (dvd_mul_left _ _) i hi

lemma low_cancel {n : ℕ} (hb : B.coeff 0=1) (h : ∀ i, i ≤ n → (B*L).coeff i=0) :
    ∀ i, i ≤ n → L.coeff i=0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have he := h i hi
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => B.coeff j*L.coeff k) i,Finset.sum_eq_single_of_mem 0
        (show 0 ∈ Finset.range (i+1) by simp)] at he
    · rwa [Nat.sub_zero,hb,one_mul] at he
    intro j hmem hj
    rw [Finset.mem_range] at hmem
    rw [ih (i-j) (by omega) (by omega),mul_zero]

lemma Rows.errors (h : Rows 1 P S B L 0 0 0) {u : R}
    (g : Rows 1 P S B L' (C u*X^19) v w) (h2 : IsUnit (2:R)) :
    u=0 ∧ v=0 ∧ w=0 := by
  have eq (i : ℕ) (hi : i<26) :
      (B*L*X^20).coeff i=(C u*X^19).coeff i+(B*L'*X^20).coeff i := by
    have he := (h.sq i hi).symm.trans (g.sq i hi)
    simp only [map_one,mul_one,zero_add,coeff_add] at he
    exact add_left_cancel he
  have hu := eq 19 (by decide)
  rw [high_shift _ (by decide),high_shift (B*L') (by decide),add_zero,
    coeff_C_mul_X_pow,if_pos rfl] at hu
  have he : ∀ i, i≤5 → L.coeff i=L'.coeff i := by
    intro i hi
    apply sub_eq_zero.mp
    rw [← coeff_sub]
    apply low_cancel (n:=5) h.b0 _ i hi
    intro j hj
    have hz := eq (j+20) (by omega)
    rw [coeff_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),zero_add,coeff_mul_X_pow] at hz
    rw [mul_sub,coeff_sub,hz,sub_self]
  have hv := h.odd
  rw [he 1 (by decide),he 0 (by decide),g.odd,zero_mul] at hv
  have hvan := add_left_cancel hv
  rw [mul_one] at hvan
  refine ⟨hu.symm,?_,g.last.symm.trans ((he 5 (by decide)).symm.trans h.last)⟩
  obtain ⟨t,ht⟩ := h2.exists_right_inv
  simpa only [mul_assoc,ht,mul_one,zero_mul] using congrArg (fun x => x*t) hvan

end MF01.JetRadix

namespace MF01.Hermite19.Jets
open JetRadix
variable {R T : Type*} [CommRing R] [CommRing T]
variable {z a b : R} {m s q : R[X]} {L : T[X]} {u v w : T}

lemma rows_low {P S B : T[X]} (h : JetRadix.Rows 1 P S B L (C u*X^19) v w) :
    (∀ i, i≤18 → (S^2-P).coeff i=0) ∧ (∀ i, i≤9 → (B^2-S).coeff i=0) := by
  constructor
  · intro i hi
    rw [coeff_sub,h.sq i (by omega),map_one,mul_one,mul_one,coeff_add,coeff_add,
      high_shift _ (by omega),high_shift _ (by omega),add_zero,add_zero,sub_self]
  intro i hi
  rw [coeff_sub,h.fourth i (by omega),map_one,mul_one,sub_self]

lemma approx_mod {I : Ideal R} (f : R →+* T) (hf : ∀ x, f x = 0 → x ∈ I)
    (hm : m.natDegree ≤ 4) (hs : s.natDegree ≤ 16) (hq : q.natDegree ≤ 8)
    (hm0 : m.coeff 0=1) (hm1 : m.coeff 1=2) (hs0 : s.coeff 0=1) (hq0 : q.coeff 0=1)
    (h : JetRadix.Rows 1 (original (f z) (f a) (f b) (m.map f)) (s.map f)
      (q.map f) L (C u*X^19) v w) : Approx I z a b m s q := by
  refine ⟨hm,hs,hq,hm0,hm1,hs0,hq0,?_,?_⟩
  · intro i hi
    apply hf
    rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,map_original]
    exact (rows_low h).1 i hi
  intro i hi
  apply hf
  rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow]
  exact (rows_low h).2 i hi

end MF01.Hermite19.Jets
