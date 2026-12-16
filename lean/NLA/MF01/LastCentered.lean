import NLA.MF01.LastLinear

/-! A small binomial calculation for centered inputs of degree at most six.
The unexpanded binomial coefficients work in any characteristic. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F]

structure Centered (U : F[X]) : Prop where
  start : U.coeff 0=1
  second : U.coeff 1=0
  degree : U.natDegree≤6

namespace Centered
variable {U : F[X]} (h : Centered U)

lemma through_nine (H : F[X]) (n i : ℕ) (hn : 4≤n) (hi : i≤9) :
    ((1+H*X^2)^n).coeff i =
    ∑ j ∈ Finset.range 5, (if 2*j≤ i then (H^j).coeff (i-2*j) else 0)*(n.choose j:F) := by
  rw [add_comm,add_pow,finsetSum_coeff]
  refine (Finset.sum_subset (Finset.range_mono (show 5≤n+1 by omega)) ?_).symm.trans ?_
  · intro j _ hj
    have hz : ¬2*j≤ i := by rw [Finset.mem_range] at hj;omega
    rw [one_pow,mul_one,coeff_mul_natCast,mul_pow,← pow_mul,coeff_mul_X_pow',if_neg hz,zero_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow,mul_one,coeff_mul_natCast,mul_pow,← pow_mul,coeff_mul_X_pow']

lemma coeff_conv (P R : F[X]) (n : ℕ) :
    (P*R).coeff n=∑ i ∈ Finset.range (n+1), P.coeff i*R.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i*R.coeff j)]

include h

lemma expand :
    ∃ H : F[X], U=1+H*X^2 ∧ H.coeff 0=U.coeff 2 ∧ H.coeff 1=U.coeff 3 ∧
      H.coeff 2=U.coeff 4 ∧ H.coeff 3=U.coeff 5 ∧ H.coeff 4=U.coeff 6 ∧
      H.coeff 5=0 ∧ H.coeff 7=0 := by
  have hd : X^2∣U-1 := by
    rw [X_pow_dvd_iff]
    intro i hi
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> norm_num [coeff_one,h.start,h.second]
  obtain ⟨H,hH⟩ := hd
  have hh (i : ℕ) : H.coeff i=U.coeff (i+2) := by
    rw [← coeff_X_pow_mul _ 2,← hH,coeff_sub,coeff_one,if_neg (by omega),sub_zero]
  refine ⟨H,by linear_combination hH,hh 0,hh 1,hh 2,hh 3,hh 4,?_,?_⟩
  · rw [hh];exact coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by decide))
  rw [hh];exact coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by decide))

lemma pow9 {n : ℕ} (hn : 4≤n) :
    (U^n).coeff 9=(n.choose 2:F)*(2*U.coeff 3*U.coeff 6+2*U.coeff 4*U.coeff 5)+
      (n.choose 3:F)*(3*U.coeff 2^2*U.coeff 5+6*U.coeff 2*U.coeff 3*U.coeff 4+U.coeff 3^3)+
      (n.choose 4:F)*(4*U.coeff 2^3*U.coeff 3) := by
  obtain ⟨H,he,h0,h1,h2,h3,h4,h5,h7⟩ := h.expand
  conv_lhs => rw [he,through_nine H _ _ hn (by decide)]
  norm_num [Finset.sum_range_succ,coeff_one,h7]
  simp only [show H^4=H^3*H from pow_succ _ 3,show H^3=H^2*H from pow_succ _ 2,
    sq H,coeff_conv]
  norm_num [Finset.sum_range_succ,h0,h1,h2,h3,h4,h5]
  ring

lemma pow_low {n : ℕ} (hn : 4≤n) :
    (U^n).coeff 0=1 ∧
    (U^n).coeff 1=0 ∧
    (U^n).coeff 2=(n:F)*U.coeff 2 ∧
    (U^n).coeff 3=(n:F)*U.coeff 3 ∧
    (U^n).coeff 4=(n:F)*U.coeff 4+(n.choose 2:F)*U.coeff 2^2 ∧
    (U^n).coeff 5=(n:F)*U.coeff 5+(n.choose 2:F)*(2*U.coeff 2*U.coeff 3) ∧
    (U^n).coeff 6=(n:F)*U.coeff 6+(n.choose 2:F)*(2*U.coeff 2*U.coeff 4+U.coeff 3^2)+(n.choose 3:F)*U.coeff 2^3 ∧
    (U^n).coeff 7=(n.choose 2:F)*(2*U.coeff 2*U.coeff 5+2*U.coeff 3*U.coeff 4)+(n.choose 3:F)*(3*U.coeff 2^2*U.coeff 3) := by
  obtain ⟨H,he,h0,h1,h2,h3,h4,h5,h7⟩ := h.expand
  have hc := through_nine H n
  have hk (i : ℕ) (hi : i≤9) := hc i hn hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    conv_lhs => rw [he,hk _ (by decide)]
    norm_num [Finset.sum_range_succ,coeff_one,h0,h1,h2,h3,h4,h5]
  all_goals
    try simp only [show H^3=H^2*H from pow_succ _ 2,sq H,coeff_conv]
    norm_num [Finset.sum_range_succ,h0,h1,h2,h3,h4,h5]
    ring

lemma cube6 :
    (U^3).coeff 6=3*U.coeff 6+3*(2*U.coeff 2*U.coeff 4+U.coeff 3^2)+U.coeff 2^3 := by
  conv_lhs => rw [pow_succ,sq]
  simp only [coeff_conv]
  norm_num [Finset.sum_range_succ,h.start,h.second]
  ring

end Centered
end MF01.LastGate
