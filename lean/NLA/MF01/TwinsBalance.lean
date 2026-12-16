import NLA.MF01.TwinsEleven

/-! The right contribution vanishes identically on its ninth
row, so the left constraint no longer contains a right parameter. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13] {P U : F[X]} {H j : F}

theorem Side.right_balance (h : Side 14 P U H j) :
    2*(P^2).coeff 5-3*U.coeff 3*H=0 := by
  obtain ⟨a,b,hr⟩ := h.right
  have he := hr.eleven h (by simp [two,coeff_one])
    (by unfold two;compute_degree;decide)
  have hu : (two a b).coeff 1=a := by
    norm_num [two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow]
  rw [he,hu,hr.high,eleven_two,hr.ninth,mul_zero,mul_zero]

theorem Side.left_balance (h : Side 12 P U H j)
    (he : 2*(P^2).coeff 5-3*U.coeff 3*H=0) :
    ∃ a b c d, Read P U (four a b c d) H j ∧
      (four a b c d^7).coeff 11+4*a*H=0 := by
  obtain ⟨a,b,c,d,hr⟩ := h.left
  have hf := hr.eleven h (by simp [four,two,coeff_one])
    (by unfold four two;compute_degree;decide)
  have hu : (four a b c d).coeff 1=a := by
    norm_num [four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow]
  rw [he,hu] at hf
  have hn : (-4:F)≠0 := by
    rw [neg_ne_zero,show (4:F)=2^2 by norm_num]
    exact pow_ne_zero 2 two_unit13
  exact ⟨a,b,c,d,hr,(mul_eq_zero.mp hf.symm).resolve_left hn⟩

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

variable [CharP (ResidueField V) 13]

structure Balance (z : Chart r) (H j : ResidueField V) : Prop extends Joint z H j where
  highL : 2*z.l=3*(z.U.map π).coeff 3*H
  highR : 2*z.q=3*(z.W.map π).coeff 3*H
  constraint : ∃ a b c d, Read (z.P.map π) (z.U.map π) (four a b c d) H (-j) ∧
    (four a b c d^7).coeff 11+4*a*H=0

theorem Joint.balance {z : Chart r} {H j : ResidueField V} (h : Joint z H j) :
    Balance z H j := by
  have hr : 2*z.q=3*(z.W.map π).coeff 3*H := by
    rw [Chart.q,← coeff_map,Polynomial.map_pow]
    exact sub_eq_zero.mp h.right.right_balance
  have hl : 2*z.l=3*(z.U.map π).coeff 3*H := by
    have he := h.equation
    rw [Chart.m] at he
    linear_combination he-hr
  refine ⟨h,hl,hr,h.left.left_balance ?_⟩
  rw [Chart.l,← coeff_map,Polynomial.map_pow] at hl
  exact sub_eq_zero.mpr hl

def BalancedPair (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r) (H j : ResidueField V), Balance z H j

theorem balance (h : Classified c) : BalancedPair c := by
  obtain ⟨f,g,r,z,H,j,hh⟩ := join h
  exact ⟨f,g,r,z,H,j,hh.balance⟩

end MF01.LastGate.ContactLift.Ends.Twins
