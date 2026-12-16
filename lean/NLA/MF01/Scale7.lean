import NLA.MF01.Reduction7

/-! Homogeneous scaling in the four free coordinates of the cubic chart. -/
open Polynomial IsLocalRing
namespace MF01.Hermite7
open Hermite19 (K emb)

variable {R F : Type*} [CommRing R] [Field F]

noncomputable def cubic (a b c : R) : R[X] :=
  X^3+C a*X^2+C b*X+C c

lemma cubic_map (π : R →+* F) (a b c : R) :
    (cubic a b c).map π = cubic (π a) (π b) (π c) := by
  simp only [cubic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]

lemma cubic_props [Nontrivial R] (a b c : R) :
    (cubic a b c).Monic ∧ (cubic a b c).natDegree = 3 := by
  have hd : (cubic a b c).natDegree ≤ 3 := by dsimp [cubic];compute_degree!
  have ht : (cubic a b c).coeff 3 = 1 := by
    norm_num [cubic,coeff_C_mul_X_pow,coeff_C_mul_X]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 3 hd ht,
    natDegree_eq_of_le_of_coeff_ne_zero hd (ht.symm ▸ one_ne_zero)⟩

lemma cubic_repr {D : R[X]} (hm : D.Monic) (hd : D.natDegree = 3) :
    D = cubic (D.coeff 2) (D.coeff 1) (D.coeff 0) := by
  ext i
  have ht := hm.coeff_natDegree
  rw [hd] at ht
  by_cases hi : i ≤ 3
  · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;>
      norm_num [cubic,coeff_C_mul_X_pow,coeff_C_mul_X,ht]
  · have hh : (cubic (D.coeff 2) (D.coeff 1) (D.coeff 0)).natDegree ≤ 3 := by
      dsimp [cubic];compute_degree!
    rw [coeff_eq_zero_of_natDegree_lt (show D.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by omega))]

lemma scaled_cubic (z a b c : K) :
    dil z 3 (cubic a b c) = cubic (a*z) (b*z^2) (c*z^3) := by
  ext i
  rw [dil_coeff z (cubic_props a b c).2.le]
  by_cases hi : i ≤ 3
  · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;>
      simp only [cubic,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_X_pow] <;> norm_num
  · rw [coeff_eq_zero_of_natDegree_lt ((cubic_props _ _ _).2.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((cubic_props _ _ _).2.trans_lt (by omega)),zero_mul]

lemma scaled_H (z : K) : dil z 28 (H 1) = H z := by
  ext i
  rw [dil_coeff z (H_deg 1)]
  have part (x : K) (j : ℕ) :
      (if i=j then x else 0) * z^(28-i) = (if i=j then x*z^(28-j) else 0) := by
    by_cases h : i=j <;> simp [h]
  simp only [H,coeff_add,coeff_C_mul_X_pow,add_mul,one_pow,mul_one,part,Nat.reduceSub]

lemma scaled {a b c g : K} {S B L E : K[X]}
    (hs : Six (X^21*cubic a b c*(X+1)^8+C g*H 1) S B L E) (z : K) :
    ∃ s u l e : K[X], Six (X^21*cubic (a*z) (b*z^2) (c*z^3)*(X+C z)^8+
      C (g*z^4)*H z) s u l e := by
  have h := hs.dilate z
  have hx : (X^21:K[X]).natDegree ≤ 21 := natDegree_X_pow_le _
  have hy : (X+1:K[X]).natDegree ≤ 1 := (natDegree_X_add_C 1).le
  have hy' : ((X+1:K[X])^8).natDegree ≤ 8 := by rw [natDegree_pow];omega
  have hd := (cubic_props a b c).2.le
  have hxy := natDegree_mul_le_of_le hx hd
  have h1 := natDegree_mul_le_of_le hxy hy'
  have h2 : (C g*H 1).natDegree ≤ 32 := (natDegree_C_mul_le _ _).trans
    ((H_deg _).trans (by decide))
  have hz := dil_pow z (natDegree_X_le (R:=K)) 21
  have hz' := dil_pow z hy 8
  rw [mul_one,dil_X] at hz
  rw [mul_one,dil_X_add_one] at hz'
  have hh := dil_mul_C_left z 4 g (H_deg 1)
  have hv := dil_mul z hxy hy'
  norm_num only [Nat.reduceAdd] at hv hh h1
  have hu := dil_mul z hx hd
  norm_num only [Nat.reduceAdd] at hu
  rw [dil_add z h1 h2,hv,hu,hz,scaled_cubic,hz',hh,scaled_H] at h
  exact ⟨_,_,_,_,h⟩

end MF01.Hermite7
