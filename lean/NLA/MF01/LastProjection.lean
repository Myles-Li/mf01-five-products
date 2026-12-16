import NLA.MF01.LastIntegral

/-! Three scalar projections. We double the skew row to avoid division
by 2. Any two projected quadratics share a projective root. -/
open Polynomial
namespace MF01.LastGate

inductive Row where
  | sixth | fifth | skew

variable {R : Type*} [CommRing R]

noncomputable def project (B F : R[X]) : Row → R
  | .sixth => (rem8 B F).coeff 6
  | .fifth => (rem8 B F).coeff 5
  | .skew => 2*(rem8 B F).coeff 3-B.coeff 7*(rem8 B F).coeff 4

structure Quad (R : Type*) where
  a : R
  b : R
  c : R

def Quad.atPair (q : Quad R) (u v : R) := q.a*u^2 - 2*q.b*u*v + q.c*v^2

noncomputable def rows (S B L E : R[X]) (i : Row) : Quad R :=
  ⟨project B (B^2-S) i,project B E i,project B (L^2) i⟩

lemma project_form (S B L E : R[X]) (u v : R) (i : Row) :
    project B (lastForm S B L E u v) i=(rows S B L E i).atPair u v := by
  cases i <;> simp only [rows,Quad.atPair,project,rem8,lastForm,coeff_sub,coeff_add,
    coeff_C_mul] <;> ring

lemma eval_rows {S B L E : R[X]} {u v : R} (h : LastRoot S B L E u v) (i : Row) :
    (rows S B L E i).atPair u v=0 := by
  rw [← project_form]
  unfold LastRoot at h
  cases i with
  | sixth => exact coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt (by decide : 4<6))
  | fifth => exact coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt (by decide : 4<5))
  | skew => exact sub_eq_zero.mpr h.skew

def resultant2 (p q : Quad R) :=
  (p.a*q.c-p.c*q.a)^2-4*(p.a*q.b-p.b*q.a)*(p.b*q.c-p.c*q.b)

def det3 (p q t : Quad R) :=
  (p.b*q.c-p.c*q.b)*t.a+(p.c*q.a-p.a*q.c)*t.b+(p.a*q.b-p.b*q.a)*t.c

variable [IsDomain R] {u v : R} {p q t : Quad R}

lemma resultant_zero (hn : u≠0 ∨ v≠0) (hp : p.atPair u v=0) (hq : q.atPair u v=0) :
    resultant2 p q=0 := by
  unfold Quad.atPair at hp hq
  by_cases hu : u=0
  · have hv := hn.resolve_left (not_not.mpr hu)
    simp only [hu,zero_pow (by decide : 2≠0),mul_zero,zero_mul,sub_zero,zero_add] at hp hq
    simp [resultant2,(mul_eq_zero.mp hp).resolve_right (pow_ne_zero 2 hv),
      (mul_eq_zero.mp hq).resolve_right (pow_ne_zero 2 hv)]
  by_cases hv : v=0
  · simp only [hv,zero_pow (by decide : 2≠0),mul_zero,sub_zero,add_zero] at hp hq
    simp [resultant2,(mul_eq_zero.mp hp).resolve_right (pow_ne_zero 2 hu),
      (mul_eq_zero.mp hq).resolve_right (pow_ne_zero 2 hu)]
  have h1 : (p.a*q.c-p.c*q.a)*u=2*(p.b*q.c-p.c*q.b)*v := by
    apply mul_left_cancel₀ hu
    linear_combination q.c*hp-p.c*hq
  have h2 : (p.a*q.c-p.c*q.a)*v=2*(p.a*q.b-p.b*q.a)*u := by
    apply mul_left_cancel₀ hv
    linear_combination p.a*hq-q.a*hp
  apply mul_right_cancel₀ (mul_ne_zero hu hv)
  unfold resultant2
  linear_combination (p.a*q.c-p.c*q.a)*v*h1+2*(p.b*q.c-p.c*q.b)*v*h2

lemma det_zero (hn : u≠0 ∨ v≠0) (hp : p.atPair u v=0) (hq : q.atPair u v=0)
    (ht : t.atPair u v=0) : det3 p q t=0 := by
  unfold Quad.atPair at hp hq ht
  unfold det3
  rcases hn with hu|hv
  · apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    linear_combination (q.b*t.c-q.c*t.b)*hp+(p.c*t.b-p.b*t.c)*hq+(p.b*q.c-p.c*q.b)*ht
  · apply mul_right_cancel₀ (pow_ne_zero 2 hv)
    linear_combination (q.a*t.b-q.b*t.a)*hp+(p.b*t.a-p.a*t.b)*hq+(p.a*q.b-p.b*q.a)*ht

theorem necessary {P S B L E : R[X]} (h : FullRows P S B L E) :
    let r := rows S B L E
    det3 (r .sixth) (r .fifth) (r .skew)=0 ∧ ∀ i j, resultant2 (r i) (r j)=0 := by
  obtain ⟨u,v,hn,he⟩ := h.root
  exact ⟨det_zero hn (eval_rows he _) (eval_rows he _) (eval_rows he _),
    fun i j => resultant_zero hn (eval_rows he i) (eval_rows he j)⟩

end MF01.LastGate
