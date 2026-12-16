import NLA.MF01.TripleScaled

/-! The complete remainder and the exact error of replacing B,S
by the two local approximants. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g}
local notation "π" => residue V

noncomputable def Frame.I (f : Frame c) := f.L+C (f.E.coeff 8)
noncomputable def Frame.F (f : Frame c) := rem8 c.B f.E

lemma Frame.divide (f : Frame c) : f.A=c.B*f.I+f.F := by
  apply mul_left_cancel₀ (C_ne_zero.mpr f.hd)
  rw [← f.gap,c.prog.quotient,f.ql,f.qe,I,F,rem8];ring

lemma Frame.degreeF (f : Frame c) : f.F.natDegree≤6 := by
  have ht : TailSpace c.B c.L c.E :=
    ⟨c.prog.degL,c.prog.zeroL,c.prog.skewL,c.prog.degE,c.prog.skewE⟩
  rw [f.ql,f.qe] at ht
  have h := ht.cancel f.hd
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [F,rem8,coeff_sub,coeff_C_mul]
  by_cases he : i=7
  · rw [he,h.skewE,mul_comm,sub_self]
  by_cases he' : i=8
  · rw [he',c.prog.topB,mul_one,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (h.degE.trans_lt (by omega : 8 < i)),
    coeff_eq_zero_of_natDegree_lt (c.prog.degB.trans_lt (by omega : 8 < i)),mul_zero,sub_zero]

lemma Frame.projectF (f : Frame c) (i : Row) : project c.B f.E i=project c.B f.F i := by
  have he : rem8 c.B f.F=f.F := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (f.degreeF.trans_lt (by decide : 6<8)),
      map_zero,zero_mul,sub_zero]
  cases i <;> simp only [project,he] <;> rfl

lemma Roots.full (r : Roots g) :
    f.F=X^12*r.T+2*X^6*r.R*r.K-C f.u*g.H-X^3*r.U*f.I+
      (C f.d*r.K^2-C f.b*r.N*f.I) := by
  have h := g.eqn
  rw [f.value,map_mul] at h
  have he := f.gap
  rw [f.divide] at he
  apply mul_left_cancel₀ (C_ne_zero.mpr f.hd)
  linear_combination -he-h+X^12*r.sqR+
    (c.S+X^6*r.R+C f.d*r.K)*r.globalR-C f.d*f.I*r.globalU

lemma Roots.left (r : Roots g) :
    X^3∣f.F-(C f.d*r.K^2-C f.b*r.N*f.I) := by
  rw [r.full,add_sub_cancel_right]
  have hx := (pow_dvd_pow _ (by decide : 3≤12)).trans g.left
  refine dvd_sub (dvd_sub (dvd_add ?_ ?_) (dvd_mul_of_dvd_right hx _)) ?_
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

end MF01.LastGate.ContactLift.Ends.Triple
