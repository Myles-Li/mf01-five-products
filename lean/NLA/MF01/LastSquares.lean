import NLA.MF01.LastLinear

/-! Square classification of the zero differential case, including
the double-root quadratic and the constant and linear degeneracies. -/
open Polynomial IsLocalRing
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]

noncomputable def short (d t : F) := 1-C d*X+C t*X^2

omit [CharP F 13] in
lemma short_ne (d t : F) : short d t≠0 := by
  intro hn
  have he := congrArg (eval (0:F)) hn
  simp [short] at he

lemma short_pow (d t : F) : (short d t)^13=1-C (d^13)*X^13+C (t^13)*X^26 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [short,add_pow_char _ _ 13,sub_pow_char (p:=13),one_pow,mul_pow,mul_pow,
    ← pow_mul,← map_pow,← map_pow]

omit [CharP F 13] in
lemma short_sep {d t : F} (h : d^2≠4*t) : (short d t).Separable := by
  have he : (derivative (short d t))^2-4*C t*short d t=C (d^2-4*t) := by
    rw [short,map_add,map_sub,derivative_one,derivative_mul,derivative_C,derivative_X,
      derivative_mul,derivative_C,derivative_X_pow]
    simp only [map_sub,map_mul,map_pow,Nat.cast_ofNat,map_ofNat,show 2-1=1 by decide,pow_one]
    ring
  refine ⟨-C ((d^2-4*t)⁻¹)*4*C t,C ((d^2-4*t)⁻¹)*derivative (short d t),?_⟩
  have h1 : C ((d^2-4*t)⁻¹)*C (d^2-4*t)=1 := by
    rw [← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr h),map_one]
  linear_combination C ((d^2-4*t)⁻¹)*he+h1

lemma short_double {d t : F} (h : d^2=4*t) :
    short d t=(1-C (d/2)*X)^2 := by
  have he : C d=2*C (d/2) := (dbl_C d).symm
  have ht : C t=C (d/2)^2 := by
    have hz : (d/2)^2=t := by
      rw [div_pow,div_eq_iff (pow_ne_zero 2 two_unit13)]
      linear_combination h
    rw [← map_pow,hz]
  rw [short,he,ht]
  ring

omit [CharP F 13] in
lemma extract_sq {B W U : F[X]} (hb : B≠0) (he : W^2=B^2*U) :
    ∃ N : F[X], U=N^2 := by
  obtain ⟨N,hn⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (by decide : 2≠0)).mp (show B^2 ∣ W^2 from ⟨U,he⟩)
  rw [hn,mul_pow] at he
  exact ⟨N,(mul_left_cancel₀ (pow_ne_zero _ hb) he).symm⟩

theorem static_squares {d t : F} {U W : F[X]}
    (he : W^2=(1-C (d^13)*X^13+C (t^13)*X^26)*U) :
    (d^2=4*t ∧ ∃ N : F[X], U=N^2) ∨
    (d^2≠4*t ∧ ∃ N : F[X], U=short d t*N^2) := by
  rw [← short_pow] at he
  have hn := short_ne d t
  by_cases hd : d^2=4*t
  · rw [short_double hd] at he hn
    rw [← pow_mul,mul_comm 2, pow_mul] at he
    exact .inl ⟨hd,extract_sq (pow_ne_zero _ (fun h => hn (by rw [h];simp))) he⟩
  rw [show (13:ℕ)=6*2+1 by decide,pow_succ (short d t),pow_mul,mul_assoc] at he
  obtain ⟨D,hD⟩ := extract_sq (pow_ne_zero _ hn) he
  obtain ⟨N,hN⟩ := ((short_sep hd).squarefree.dvd_pow_iff_dvd (by decide : 2≠0)).mp
    (show short d t ∣ D^2 from ⟨U,hD.symm⟩)
  rw [hN,mul_pow,sq (short d t),mul_assoc] at hD
  exact .inr ⟨hd,N,mul_left_cancel₀ hn hD⟩

end MF01.LastGate
