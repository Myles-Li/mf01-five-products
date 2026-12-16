import NLA.MF01.CrossLiftAxisJ

open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] {D P : F[X]} {a b j : F}

structure Triangle (D P : F[X]) (j : F) : Prop where
  monic : D.Monic
  degree : D.natDegree=3
  c0 : D.coeff 0=0
  bn : D.coeff 1≠0
  degP : P.natDegree≤12
  zero : P.coeff 2=0
  eq : ∀ i, i<13 → (br 2 D P).coeff i=2*(derivative (C j*X^12)).coeff i

lemma explicit_br (D P : F[X]) (hm : D.Monic) (hd : D.natDegree=3) (hc : D.coeff 0=0) :
    br 2 D P=X^3*derivative P+C (D.coeff 2)*(X^2*derivative P)+
      C (D.coeff 1)*(X*derivative P)-
      (C 6*(X^2*P)+C (4*D.coeff 2)*(X*P)+C (2*D.coeff 1)*P) := by
  unfold br
  conv_lhs => rw [cubic_eq hm hd,hc,map_zero,add_zero]
  simp only [map_add,derivative_X_pow,derivative_C_mul,derivative_X,Nat.cast_ofNat,
    Nat.reduceSub,map_mul,map_ofNat]
  ring

namespace Triangle
variable (h : Triangle D P j)
include h

lemma initial [CharP F 13] : P.coeff 0=0 ∧ P.coeff 1=0 := by
  have h0 := h.eq 0 (by decide)
  have h1 := h.eq 1 (by decide)
  rw [explicit_br D P h.monic h.degree h.c0] at h0 h1
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow_mul',coeff_derivative,
    coeff_X_mul,coeff_X_pow,coeff_X_mul_zero] at h0 h1
  norm_num only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_one,Nat.cast_ofNat,Nat.cast_zero,
    Nat.reduceLeDiff,if_false,mul_zero,zero_mul,zero_add,add_zero] at h0 h1
  have hu : (2:F)*D.coeff 1*P.coeff 0=0 := by linear_combination -h0
  have hh := (mul_eq_zero.mp hu).resolve_left (mul_ne_zero (by
    exact two_unit13) h.bn)
  refine ⟨hh,?_⟩
  rw [hh] at h1
  apply mul_left_cancel₀ h.bn
  linear_combination -h1

lemma recur (i : ℕ) (hi : i+3<13) :
    (i+1:F)*D.coeff 1*P.coeff (i+3)+
      ((i:F)-2)*D.coeff 2*P.coeff (i+2)+((i:F)-5)*P.coeff (i+1)=
        2*(derivative (C j*X^12)).coeff (i+3) := by
  have he := h.eq (i+3) hi
  rw [explicit_br D P h.monic h.degree h.c0] at he
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow_mul',if_pos (by omega : 3≤ i+3),
    if_pos (by omega : 2≤ i+3),Nat.add_sub_cancel,show i+3-2=i+1 by omega,
    coeff_X_mul,coeff_derivative] at he ⊢
  push_cast at he ⊢
  linear_combination he

variable [CharP F 13]

lemma low (i : ℕ) (hi : i<11) : P.coeff i=0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact h.initial.1
    | 1 => exact h.initial.2
    | 2 => exact h.zero
    | i+3 =>
      have he := h.recur i (by omega)
      rw [ih (i+2) (by omega) (by omega),ih (i+1) (by omega) (by omega),
        mul_zero,mul_zero,add_zero,add_zero,coeff_derivative,coeff_C_mul_X_pow,
        if_neg (by omega),zero_mul,mul_zero] at he
      have hn : (i+1:F)≠0 := by
        rw [← Nat.cast_succ]
        intro hn
        have := (CharP.cast_eq_zero_iff F 13 _).mp hn
        omega
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hn h.bn)

end Triangle
end MF01.LastGate.CrossLift
