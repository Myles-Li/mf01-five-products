import NLA.MF01.TwinsLowerRight

/-! The sum of the third rows uses the degree bound on the global
lower error. This interpolation step works modulo t, even when
the quotient has zero divisors. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


lemma jet_three_sum {J : R[X]} (hd : J.natDegree≤6)
    (hx : ∀ i, i<3 → J.coeff i=0) (hy : ∀ i, i<3 → (taylor 1 J).coeff i=0) :
    J.coeff 3+(taylor 1 J).coeff 3=0 := by
  have he : J=pack 7 J.coeff := by
    ext i
    rw [coeff_pack]
    split
    · rfl
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  have h : taylor 1 J=taylor 1 (pack 7 J.coeff) := congrArg (taylor 1) he
  have h0 := hy 0 (by decide)
  have h1 := hy 1 (by decide)
  have h2 := hy 2 (by decide)
  rw [h] at h0 h1 h2 ⊢
  simp only [pack,Finset.sum_range_succ,Finset.sum_range_zero,map_add,map_zero,taylor_mul,
    taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,coeff_X_add_C_pow,
    hx 0 (by decide),hx 1 (by decide),hx 2 (by decide)] at h0 h1 h2 ⊢
  norm_num [Nat.choose] at h0 h1 h2 ⊢
  linear_combination 20*h0-10*h1+4*h2

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

variable {t : V} {M P Q : V[X]}

lemma fit_mod {n : ℕ} (φ : V →+* R) (ht : φ t=0) (h : Fits t n P Q) :
    P.map φ=X^n := by
  ext i
  rw [coeff_map,h.coeff,coeff_X_pow]
  by_cases he : i=n
  · rw [if_pos he,he,h.top,Nat.sub_self,pow_zero,mul_one,map_one]
  rw [if_neg he]
  by_cases hu : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hu),zero_mul,map_zero]
  rw [map_mul,map_pow,ht,zero_pow (by omega : n-i≠0),mul_zero]

lemma unshift_mod {n : ℕ} (φ : V →+* R) (ht : φ t=0) (h : Fits t n (taylor 1 P) Q) :
    P.map φ=(X-1)^n := by
  have he := fit_mod φ ht h
  rw [map_taylor,map_one] at he
  have hu := congrArg (taylor (-1:R)) he
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,taylor_pow,taylor_X,map_neg,map_one,
    ← sub_eq_add_neg] at hu

lemma Compare.mod3 (φ : V →+* R) (ht : φ t=0) (h : Compare t 8 3 8 P M)
    (hd : M.natDegree<4) : M.map φ=C (φ (P.coeff 3))*X^3 := by
  ext i
  rw [coeff_map,coeff_C_mul_X_pow]
  by_cases hi : i≤3
  · rw [h.early i hi]
    by_cases he : i=3
    · rw [he,if_pos rfl,Nat.sub_self,pow_zero,mul_one]
    rw [if_neg he,map_mul,map_pow,ht,zero_pow (by omega : 3-i≠0),mul_zero]
  rw [if_neg (by omega),coeff_eq_zero_of_natDegree_lt (hd.trans_le (by omega)),map_zero]

end MF01.LastGate.ContactLift.Ends.Twins
