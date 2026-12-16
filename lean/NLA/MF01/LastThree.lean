import NLA.MF01.LastCentered

/-! Three small equations for every centered sextic. The first two
are linear in θ and the coefficient at gap 20. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]

def moment (b c d e f θ g : F) :=
  (5*b^3-3*b*d+5*c^2-4*f)*g+(5*b^2*c-5*b*e+3*c*d)*θ

def balance (b c d e f θ g : F) :=
  (-6*b*c-5*e)*g+(5*b^3+6*b*d+4*c^2-3*f)*θ

def ninthC (b c d e f : F) :=
  -5*b^3*c-4*b^2*e+5*b*c*d+3*c^3-c*f-d*e

noncomputable def quadFlow (b θ g : F) :=
  C (6*θ)+C (7*g)*X+C (b*θ)*X^2

omit [CharP F 13] in
lemma quad_prod (P : F[X]) (b θ g : F) (i : ℕ) :
    (quadFlow b θ g*P).coeff i=6*θ*P.coeff i+
    (if 1≤ i then 7*g*P.coeff (i-1) else 0)+
    (if 2≤ i then b*θ*P.coeff (i-2) else 0) := by
  rw [quadFlow,add_mul,add_mul,mul_right_comm _ X P,mul_right_comm _ (X^2) P,
    coeff_add,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_C_mul]
  have h : (C (7*g)*P*X).coeff i=if 1≤ i then 7*g*P.coeff (i-1) else 0 := by
    simpa only [pow_one,coeff_C_mul] using coeff_mul_X_pow' (C (7*g)*P) 1 i
  rw [h]

namespace Centered
variable {U : F[X]} (h : Centered U)
local notation "b" => U.coeff 2
local notation "c" => U.coeff 3
local notation "d" => U.coeff 4
local notation "e" => U.coeff 5
local notation "f" => U.coeff 6

include h

lemma at9 : (U^10).coeff 9=ninthC b c d e f := by
  rw [h.pow9 (by decide : 4≤10),ninthC]
  norm_num [Nat.choose]
  linear_combination (65*b^3*c+28*b^2*e+55*b*c*d+9*c^3+7*c*f+7*d*e)*(zero13 (F:=F))

lemma at7 (θ g : F) : (U^5*quadFlow b θ g).coeff 7=moment b c d e f θ g := by
  obtain ⟨-,-,-,-,-,h5,h6,h7⟩ := h.pow_low (by decide : 4≤5)
  rw [mul_comm,quad_prod,moment]
  norm_num [h5,h6,h7,Nat.choose]
  linear_combination (5*g*b^3+11*g*b*d+5*g*c^2+3*g*f+15*b^2*c*θ+
    10*b*e*θ+9*c*d*θ)*(zero13 (F:=F))

lemma at6 (θ g : F) :
    lowRead U (quadFlow b θ g) 6-θ*(U^3).coeff 6=balance b c d e f θ g := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,-⟩ := h.pow_low (by decide : 4≤5)
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,-⟩ := h.pow_low (by decide : 4≤4)
  have i6 : (6:F)⁻¹=11 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination 5*(zero13 (F:=F))
  have i7 : (7:F)⁻¹=2 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination 1*(zero13 (F:=F))
  have i8 : (8:F)⁻¹=5 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination 3*(zero13 (F:=F))
  have i9 : (9:F)⁻¹=3 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination 2*(zero13 (F:=F))
  have i10 : (10:F)⁻¹=4 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination 3*(zero13 (F:=F))
  have i11 : (11:F)⁻¹=6 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination 5*(zero13 (F:=F))
  have i12 : (12:F)⁻¹=12 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination 11*(zero13 (F:=F))
  rw [lowRead,h.cube6,balance]
  norm_num [Finset.sum_range_succ,quad_prod,a0,a1,a2,a3,a4,a5,a6,
    p0,p1,p2,p3,p4,p5,p6,Nat.choose,div_eq_mul_inv,i6,i7,i8,i9,i10,i11,i12]
  linear_combination (218*g*b*c+37*g*e+236*b^3*θ+260*b*d*θ+113*c^2*θ+
    48*f*θ)*(zero13 (F:=F))

end Centered
end MF01.LastGate
