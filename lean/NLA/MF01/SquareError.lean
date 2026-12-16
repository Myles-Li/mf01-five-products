import NLA.MF01.FirstOrder
import Mathlib.Algebra.Polynomial.Derivative

/-!
An obstruction to lifting a square at a multiple zero.
The scalar dividing the error need not generate the maximal ideal.
-/
open Polynomial
namespace MF01.SquareError

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]

noncomputable def θ {A : Type*} [CommRing A] (f : A[X]) : A[X] :=
  X * derivative f

section Euler

variable {A : Type*} [CommRing A]

lemma coeff_θ (f : A[X]) (i : ℕ) : (θ f).coeff i = i * f.coeff i := by
  cases i with
  | zero => simp [θ]
  | succ i => rw [θ,coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

lemma θ_mul (f g : A[X]) : θ (f*g) = θ f * g + f * θ g := by
  simp only [θ,derivative_mul]
  ring

lemma θ_X_pow (i : ℕ) : θ (X^i : A[X]) = C (i:A) * X^i := by
  ext j
  rw [coeff_θ,coeff_C_mul,coeff_X_pow]
  split_ifs with h
  · subst j; rfl
  · simp

end Euler

variable {Q D E : R[X]} {d : R} {a n k : ℕ}

lemma cancel_scalar (hq : Q.natDegree ≤ n) (ht : Q.coeff n = 1)
    (hd : d ≠ 0) {f : R[X]} (he : Q ∣ C d * f) : Q ∣ f := by
  obtain ⟨u,hu⟩ := he
  have hx : C d ∣ u := by
    apply high_dvd hq (by rw [ht]; exact isUnit_one)
    intro i
    exact .inl (by rw [← hu,coeff_C_mul];exact dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := hx
  exact ⟨v,mul_left_cancel₀ (C_ne_zero.mpr hd) (by rw [hu,hv];ring)⟩

/-- Eliminate the ramified monomial before reducing modulo the maximal ideal. -/
lemma differential (hq : Q.natDegree ≤ n) (ht : Q.coeff n = 1)
    (hd : d ≠ 0) (he : Q^2 - X^a*D = C d * E) :
    Q ∣ D * θ E - (C (a:R)*D + θ D) * E := by
  apply cancel_scalar hq ht hd
  have h₁ : C d * θ E = 2*Q*θ Q - X^a*(C (a:R)*D + θ D) := by
    have h := congrArg θ he
    rw [show Q^2=Q*Q from sq Q,show θ (Q*Q-X^a*D) =
        θ (Q*Q)-θ (X^a*D) by simp [θ,mul_sub],
      θ_mul,θ_mul,θ_mul,θ_X_pow,show θ (C d) = 0 by simp [θ],zero_mul,zero_add] at h
    rw [← h]
    ring
  refine ⟨2*D*θ Q-(C (a:R)*D+θ D)*Q,?_⟩
  rw [mul_sub,mul_left_comm (C d) D,mul_left_comm (C d) (_+_),h₁,← he]
  ring

/-- Only the top k coefficients of the reduced error and the degrees
congruent to a+k in the residue characteristic can survive. -/
theorem restricted (π : R →+* F) (hq : Q.natDegree ≤ n) (ht : Q.coeff n = 1)
    (hd : d ≠ 0) (he : Q^2 - X^a*D = C d * E)
    (hqπ : Q.map π = X^n) (hDπ : D.map π = X^k)
    (i : ℕ) (hi : i + k < n) :
    ((i:F) - ((a:F)+k)) * (E.map π).coeff i = 0 := by
  obtain ⟨u,hu⟩ := differential hq ht hd he
  have hm : ∀ f : R[X], (θ f).map π = θ (f.map π) :=
    fun f => by rw [θ,θ,Polynomial.map_mul,Polynomial.map_X,derivative_map]
  have hh := congrArg (Polynomial.map π) hu
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,
    hm,hqπ,hDπ,θ_X_pow,Polynomial.map_natCast,map_natCast] at hh
  have hx : (X:F[X])^n ∣ X^k * (θ (E.map π) - C ((a:F)+k) * E.map π) :=
    ⟨u.map π,by rw [← hh,map_add,map_natCast,map_natCast];ring⟩
  have hz := X_pow_dvd_iff.mp hx _ hi
  rwa [coeff_X_pow_mul,coeff_sub,coeff_θ,coeff_C_mul,← sub_mul] at hz

end MF01.SquareError
