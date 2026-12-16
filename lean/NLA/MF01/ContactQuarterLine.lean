import NLA.MF01.ContactQuarterPlane
import NLA.MF01.ContactPairRank

/-! One extra order of contact forces a line in the plane. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Quarter
open Single
variable {F : Type*} [Field F] {B J E Q L R : F[X]} {t : F}

def OneSide (B E Q : F[X]) : Prop :=
  project B E .fifth+3*project B E .sixth=0 ∨
  project B E .fifth*project B Q .skew-project B E .skew*project B Q .fifth=0

lemma line_j (hr : R.natDegree≤1) (he : J=X^3*(X-1)^2*R) (hd : (X-1)^3∣J) :
    project B J .fifth+3*project B J .sixth=0 := by
  let x := R.coeff 0
  let y := R.coeff 1
  have hh : R=C x+C y*X := by
    have ha := R.as_sum_range_C_mul_X_pow' (by omega : R.natDegree<2)
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,mul_one,zero_add]
      using ha
  have h0 : J=C y*X^6+C (x-2*y)*X^5+C (y-2*x)*X^4+C x*X^3 := by
    rw [he,hh]
    simp only [map_sub,map_mul,map_ofNat]
    ring
  have hj : rem8 B J=J := by
    have ht : J.coeff 8=0 := by
      rw [h0]
      simp only [coeff_add,coeff_C_mul_X_pow]
      norm_num
    rw [rem8,ht,map_zero,zero_mul,sub_zero]
  have hy : (X-1)∣R := by
    rw [he,mul_comm (X^3),mul_assoc,pow_succ] at hd
    have hh : IsCoprime (X-1:F[X]) (X^3) := coprime01.symm.pow_right
    have hn : (X-1:F[X])≠0 := by simpa using (monic_X_sub_C (1:F)).ne_zero
    exact hh.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (pow_ne_zero 2 hn)).mp hd)
  rw [← map_one C,dvd_iff_isRoot,IsRoot,hh] at hy
  simp at hy
  simp only [project,hj]
  simp only [h0,coeff_add,coeff_C_mul_X_pow]
  norm_num
  linear_combination hy

variable [CharP F 13]

lemma Relation.one (h : Relation B J E Q)
    (hp : project B J .fifth+3*project B J .sixth=0) (hn : ∃ i, project B J i≠0) :
    OneSide B E Q := by
  obtain ⟨a,b,c,h0,h1,h2⟩ := h
  by_cases hc : c=0
  · left
    have hb : b≠0 := by
      intro hb
      obtain ⟨i,hi⟩ := hn
      have ha := (h0.resolve_right (by simp [hb,hc]))
      have he := h2 i
      rw [hb,hc,mul_zero,zero_mul,sub_zero,zero_mul,add_zero] at he
      exact mul_ne_zero ha hi he
    apply mul_left_cancel₀ (mul_ne_zero two_unit13 hb)
    linear_combination a*hp-h2 .fifth-3*h2 .sixth+
      (project B Q .fifth+3*project B Q .sixth)*hc
  right
  have ha := (mul_eq_zero.mp h1).resolve_right hc
  apply mul_left_cancel₀ hc
  have hi := h2 .fifth
  have hj := h2 .skew
  rw [ha,zero_mul] at hi hj
  linear_combination project B E .fifth*hj-project B E .skew*hi

omit [CharP F 13] in
lemma OneSide.scale (h : OneSide B E (L^2)) (v : F) :
    OneSide B (C v*E) ((C v*L)^2) := by
  rcases h with h|h
  · left
    simp only [project_scale]
    linear_combination v*h
  right
  rw [mul_pow,← map_pow C v]
  simp only [project_scale]
  linear_combination v^3*h

end MF01.LastGate.ContactLift.Quarter
