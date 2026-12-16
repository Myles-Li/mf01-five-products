import NLA.MF01.ParamSingData
import NLA.MF01.LastCenterRed

open Polynomial
namespace MF01.ParamCheck.Singular
variable {F : Type*} [Field F] [CharP F 13]

noncomputable def P (x : F) := expand x p

theorem only {x : F}
    (hf : 6*(P x^5).coeff 20+7*(P x^5).coeff 19-3*(P x^5).coeff 18=0)
    (hg : (P x^7).coeff 17*(P x^7).coeff 5-(P x^7).coeff 18*(P x^7).coeff 4=0) :
    x+4=0 := by
  have e := coeff x base p
  have h1 : Sound x base (first base) 0 := by
    have h := (((e 5 20).scale' 6).plus' ((e 5 19).scale' 7)).plus' ((e 5 18).scale' (-3))
    norm_num only [Int.cast_ofNat,Int.cast_neg,neg_mul,← sub_eq_add_neg] at h
    unfold P at hf
    rw [hf] at h
    exact h
  have h2 : Sound x base (second base) 0 := by
    have h := ((e 7 17).times' (e 7 5)).plus' (((e 7 18).times' (e 7 4)).scale' (-1))
    norm_num only [Int.cast_one,Int.cast_neg,neg_one_mul,← sub_eq_add_neg] at h
    unfold P at hg
    rw [hg] at h
    exact h
  have hh := (((lit x base left).times' h1).plus' ((lit x base right).times' h2)).plus'
    (((lit x base lift13).scale' 13).plus' ((lit x base [16,8,1]).scale' (-1)))
  have hz := hh.zero checked
  rw [Int.cast_ofNat,LastGate.zero13] at hz
  norm_num [val] at hz
  apply eq_zero_of_pow_eq_zero (n:=2)
  linear_combination -hz

end MF01.ParamCheck.Singular

namespace MF01.LastGate
variable {F : Type*} [Field F]

/-- Homogeneity with the weight on the index. No inverse of N is used. -/
def Coupled (P U : F[X]) (w N : F) : Prop :=
  ∀ i : ℕ, P.coeff i*w^i=N*U.coeff i

theorem Coupled.powers {P U : F[X]} {w N : F} (h : Coupled P U w N) (n : ℕ) :
    Coupled (P^n) (U^n) w (N^n) := by
  induction n with
  | zero =>
    intro i
    by_cases he : i=0
    · simp [he]
    simp [coeff_one,he]
  | succ n ih =>
    intro i
    rw [pow_succ,pow_succ,pow_succ,coeff_mul,coeff_mul,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    rintro ⟨j,k⟩ hj
    have he : j+k=i := Finset.mem_antidiagonal.mp hj
    change (P^n).coeff j*P.coeff k*w^i=N^n*N*((U^n).coeff j*U.coeff k)
    rw [← he,pow_add,mul_mul_mul_comm,ih j,h k]
    ring

end MF01.LastGate
