import NLA.MF01.CrossLiftTilt

open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] [CharP F 13] {u : F} {L B : F[X]}

omit [CharP F 13] in
lemma reduced_coeff (u : F) (L : F[X]) (i : ℕ) :
    (reduced u L).coeff (i+1)=(i:F)*u*L.coeff (i+1)+((i:F)-3)*L.coeff i := by
  rw [reduced,add_mul,add_mul,coeff_sub,coeff_add,coeff_add,
    mul_assoc (C u),mul_assoc (C 3),coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_X_mul,coeff_X_mul,coeff_derivative,sq X,mul_assoc,coeff_X_mul]
  cases i with
  | zero => rw [coeff_X_mul_zero];norm_num
  | succ i =>
    rw [coeff_X_mul,coeff_derivative]
    push_cast
    ring

lemma tilt_image (B : F[X]) (hu : u≠0) (hd : L.natDegree≤6) (hn : L≠0)
    (h : ∀ i, i<6 → (reduced u L).coeff i=0) :
    project B L .fifth=0 ∧ (project B L .sixth≠0 ∨ project B L .skew≠0) := by
  have he (i : ℕ) (hi : i<5) :=
    (reduced_coeff u L i).symm.trans (h (i+1) (by omega))
  have h4 : L.coeff 4=0 := by
    have hs := he 3 (by decide)
    norm_num at hs
    exact hs.resolve_left (not_or.mpr ⟨nz3,hu⟩)
  have h5 : L.coeff 5=0 := by
    have hs := he 4 (by decide)
    have hn4 : (4:F)≠0 := by rw [show (4:F)=2^2 by norm_num];exact pow_ne_zero 2 two_unit13
    rw [h4,mul_zero,add_zero,Nat.cast_ofNat] at hs
    exact (mul_eq_zero.mp hs).resolve_left (mul_ne_zero hn4 hu)
  simp only [project,low_rem hd,h4,h5,mul_zero,sub_zero]
  refine ⟨trivial,?_⟩
  by_cases h6 : L.coeff 6≠0
  · exact .inl h6
  right
  intro hs
  have h3 := (mul_eq_zero.mp hs).resolve_left two_unit13
  have h2 : L.coeff 2=0 := by
    have ht := he 2 (by decide)
    rw [h3,mul_zero,zero_add,Nat.cast_ofNat] at ht
    linear_combination -ht
  have h1 : L.coeff 1=0 := by
    have ht := he 1 (by decide)
    rw [h2,mul_zero,zero_add,Nat.cast_one] at ht
    apply mul_left_cancel₀ two_unit13
    linear_combination -ht
  have h0 : L.coeff 0=0 := by
    have ht := he 0 (by decide)
    rw [h1,mul_zero,zero_add,Nat.cast_zero] at ht
    apply mul_left_cancel₀ nz3
    linear_combination -ht
  apply hn
  ext i
  rw [coeff_zero]
  by_cases hi : i≤6
  · interval_cases i <;> first | assumption | exact not_not.mp h6
  exact coeff_eq_zero_of_natDegree_lt (by omega)

end MF01.LastGate.CrossLift
