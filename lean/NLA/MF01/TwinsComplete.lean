import NLA.MF01.TwinsThirdScale

/-! Identify the quotient and remainder in the exact program.
Restoring the constant of the quotient preserves its square column. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}


namespace Chart.Layer
variable {z : Chart r} {I Z : V[X]} {w : V}
variable (h : Layer z I Z w)
include h

lemma complete :
    c.L+C (c.E.coeff 8)=C (z.t^10)*I ∧ rem8 c.B c.E=C (z.t^13)*Z := by
  have hb := monic_of_natDegree_le_of_coeff_eq_one 8 c.prog.degB c.prog.topB
  have hn := natDegree_eq_of_le_of_coeff_ne_zero c.prog.degB
    (c.prog.topB.trans_ne one_ne_zero)
  have he : c.B*(c.L+C (c.E.coeff 8))+rem8 c.B c.E=
      c.B*(C (z.t^10)*I)+C (z.t^13)*Z := by
    have hg := z.gap_eq
    rw [h.quotient,c.prog.quotient] at hg
    unfold rem8
    simp only [map_pow] at hg ⊢
    linear_combination hg
  have hf : rem8 c.B c.E=C (z.t^13)*Z := by
    apply Outer.agree (n:=7) hb (by omega) _ ((natDegree_C_mul_le _ _).trans
      (h.degree.trans (by decide : 6≤7)))
    · exact ⟨C (z.t^10)*I-(c.L+C (c.E.coeff 8)),by linear_combination he⟩
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [rem8,coeff_sub,coeff_C_mul]
    by_cases he' : i=8
    · rw [he',c.prog.topB,mul_one,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (c.prog.degE.trans_lt (by omega : 8 < i)),
      coeff_eq_zero_of_natDegree_lt (c.prog.degB.trans_lt (by omega : 8 < i)),mul_zero,sub_zero]
  rw [hf] at he
  exact ⟨mul_left_cancel₀ hb.ne_zero (add_right_cancel he),hf⟩

lemma cap : I.natDegree≤4 := by
  have he := (natDegree_add_le c.L (C (c.E.coeff 8))).trans (max_le c.prog.degL (by simp))
  rw [h.complete.1,natDegree_C_mul (pow_ne_zero _ z.live)] at he
  exact he

lemma projectE (i : Row) : project c.B c.E i=z.t^13*project c.B Z i := by
  have he : rem8 c.B Z=Z := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by decide : 6<8)),
      map_zero,zero_mul,sub_zero]
  cases i <;> simp only [project,h.complete.2,he,coeff_C_mul]
  ring

lemma projectQ (i : Row) : project c.B (c.L^2) i=z.t^20*project c.B (I^2) i := by
  have he : C (z.t^20)*I^2=c.L^2+C (2*c.E.coeff 8)*c.L+C ((c.E.coeff 8)^2) := by
    rw [show (20:ℕ)=10*2 by decide,pow_mul,map_pow,← mul_pow,← h.complete.1]
    simp only [map_mul,map_ofNat,map_pow];ring
  have hh (n : ℕ) (hn : 4<n) := coeff_eq_zero_of_natDegree_lt (c.prog.degL.trans_lt hn)
  rw [← Quarter.project_scale,he]
  cases i <;> simp only [project,rem8,coeff_sub,coeff_C_mul,coeff_add,coeff_C,
    hh 5 (by decide),hh 6 (by decide),hh 8 (by decide)] <;> norm_num
  linear_combination -(2*c.E.coeff 8)*c.prog.skewL

end Chart.Layer

end MF01.LastGate.ContactLift.Ends.Twins
