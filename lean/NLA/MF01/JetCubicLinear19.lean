import NLA.MF01.JetCubicRoot19

open Polynomial
namespace MF01.Hermite19.Jets.Cubic

variable {F : Type*} [Field F]

lemma seventh (s : F) :
    ((1+X+C s*X^2)^9).coeff 7=36+504*s+1260*s^2+504*s^3 := by
  let t (i : ℕ) := (C s*X^2)^i*(1+X)^(9-i)*((9:ℕ).choose i:F[X])
  have h (i : ℕ) : t i =
      (1+X)^(9-i)*C (s^i*((9:ℕ).choose i:F))*X^(2*i) := by
    dsimp only [t]
    rw [mul_pow,← pow_mul,map_mul,map_natCast,map_pow]
    ring
  have hs : ((1+X+C s*X^2)^9).coeff 7=
      ∑ i ∈ Finset.range 4, (t i).coeff 7 := by
    rw [add_comm _ (C s*X^2),add_pow,finsetSum_coeff]
    symm
    apply Finset.sum_subset (Finset.range_mono (by decide))
    intro i hi hn
    rw [Finset.mem_range] at hn
    change (t i).coeff 7=0
    rw [h]
    exact JetRadix.high_shift _ (by omega)
  have he (i : ℕ) (hi : i<4) :
      (t i).coeff 7=(((9-i).choose (7-2*i)):F)*(s^i*((9:ℕ).choose i:F)) := by
    rw [h]
    conv_lhs => rw [show 7=7-2*i+2*i by omega,coeff_mul_X_pow]
    rw [coeff_mul_C,coeff_one_add_X_pow]
  rw [hs,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_zero,he 0 (by decide),he 1 (by decide),
    he 2 (by decide),he 3 (by decide)]
  norm_num [Nat.choose]
  ring

variable [CharP F 19]

lemma regular {s : F} (hs : equation s=0) : RegularSquare (1+X+C s*X^2) 1 := by
  apply regular_odd (by simp)
  rw [seventh]
  intro he
  have hp : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  unfold equation at hs
  apply one_ne_zero (α:=F)
  linear_combination (8*s^2+2*s+15)*he+(2*s^2+11*s+18)*hs-
    (448*s^5+1232*s^4-280*s^3-2530*s^2+3781*s-649)*hp

end MF01.Hermite19.Jets.Cubic
