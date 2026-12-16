import NLA.MF01.ContactConic
import NLA.MF01.ContactColumns

/-! The first octic error spans a fixed plane in the three
projections. Either the next remainder belongs to this plane, or
it is parallel to the squared quotient in the projections. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Quarter
variable {F : Type*} [Field F] {B J E Q L R : F[X]} {t : F}

noncomputable def plane (t : F) (e : Row → F) :=
  e .skew-(3*t-8)*e .sixth-(2*t-6)*e .fifth

def EitherSide (t : F) (B E Q : F[X]) : Prop :=
  plane t (project B E)=0 ∨
  ∀ i j, project B E i*project B Q j-project B E j*project B Q i=0

lemma oct_seven (t : F) : (oct t).coeff 7=t-4 := by
  have h : oct t=X^8+C (t-4)*X^7+C (6-4*t)*X^6+C (6*t-4)*X^5+
      C (1-4*t)*X^4+C t*X^3 := by
    simp only [oct,map_sub,map_ofNat,map_mul,map_one]
    ring
  rw [h]
  simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow]
  norm_num

lemma shape_j (hB : B=oct t) (hJ : J≠0) (hr : R.natDegree≤1)
    (he : J=X^3*(X-1)^2*R) :
    plane t (project B J)=0 ∧ ∃ i, project B J i≠0 := by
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
  constructor
  · simp only [plane,project,hj]
    simp only [h0,coeff_add,coeff_C_mul_X_pow,hB,oct_seven]
    norm_num
    ring
  by_contra! hn
  have hy := hn .sixth
  have hx := hn .fifth
  simp only [project,hj] at hy hx
  simp only [h0,coeff_add,coeff_C_mul_X_pow] at hy hx
  norm_num at hy hx
  rw [hy] at hx
  simp at hx
  exact hJ (by rw [h0,hy,hx];simp)

variable [CharP F 13]

lemma Relation.either (h : Relation B J E Q)
    (hp : plane t (project B J)=0) (hn : ∃ i, project B J i≠0) :
    EitherSide t B E Q := by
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
    unfold plane at hp ⊢
    linear_combination a*hp-h2 .skew+(3*t-8)*h2 .sixth+(2*t-6)*h2 .fifth+
      (project B Q .skew-(3*t-8)*project B Q .sixth-(2*t-6)*project B Q .fifth)*hc
  right
  have ha := (mul_eq_zero.mp h1).resolve_right hc
  intro i j
  apply mul_left_cancel₀ hc
  have hi := h2 i
  have hj := h2 j
  rw [ha,zero_mul] at hi hj
  linear_combination project B E i*hj-project B E j*hi

omit [CharP F 13] in
lemma EitherSide.scale (h : EitherSide t B E (L^2)) (v : F) :
    EitherSide t B (C v*E) ((C v*L)^2) := by
  rcases h with h|h
  · left
    unfold plane at h ⊢
    simp only [project_scale]
    linear_combination v*h
  right
  intro i j
  rw [mul_pow,← map_pow C v]
  simp only [project_scale]
  linear_combination v^3*h i j

end MF01.LastGate.ContactLift.Quarter
