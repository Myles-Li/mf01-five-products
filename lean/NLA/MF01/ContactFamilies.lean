import NLA.MF01.ContactSingleCases
import NLA.MF01.ContactObstruction

/-! Only four one-parameter cubic families can remain over a
square. No separability or exact endpoint orders are assumed. -/
open Polynomial
namespace MF01.LastGate.ContactLift
open Single
variable {F : Type*} [Field F] [CharP F 13]
variable {D Q A S B P L E : F[X]} {u : F}

def Families (D : F[X]) : Prop :=
  (∃ t, D=X^2*(X+C t)) ∨
  (∃ t, D=X*(X-1)*(X+C t)) ∨
  (∃ t, D=(X-1)^2*(X+C t)) ∨
  (∃ t, D=(X-1)*(X+C t)^2)

omit [CharP F 13] in
lemma quad_factor (hm : D.Monic) (h3 : D.natDegree=3)
    (hq : Q.Monic) (h1 : Q.natDegree=1) (hd : Q∣D) :
    ∃ a b : F, D=Q*quadratic a b := by
  obtain ⟨R,rfl⟩ := hd
  have hr := hq.of_mul_monic_left hm
  rw [hq.natDegree_mul hr,h1] at h3
  have h2 : R.natDegree=2 := by omega
  have ht : R.coeff 2=1 := by simpa only [h2] using hr.coeff_natDegree
  refine ⟨R.coeff 1,R.coeff 0,congrArg (Q*·) ?_⟩
  have hs := R.as_sum_range_C_mul_X_pow
  rw [h2] at hs
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,ht,pow_zero,pow_one,
    map_one,one_mul,mul_one,zero_add] at hs
  unfold quadratic
  linear_combination hs

omit [CharP F 13] in
lemma lin_factor (hm : D.Monic) (h3 : D.natDegree=3)
    (hq : Q.Monic) (h2 : Q.natDegree=2) (hd : Q∣D) :
    ∃ t : F, D=Q*(X+C t) := by
  obtain ⟨R,rfl⟩ := hd
  have hr := hq.of_mul_monic_left hm
  rw [hq.natDegree_mul hr,h2] at h3
  exact ⟨R.coeff 0,congrArg (Q*·) (hr.eq_X_add_C (by omega))⟩

lemma double_quad {a b : F} (ha : a^2=4*b) :
    quadratic a b=(X+C (a/2))^2 := by
  have ht : 2*(a/2)=a := by rw [mul_div_cancel₀ _ two_unit13]
  have hb : (a/2)^2=b := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (two_unit13 (F:=F)))
    rw [← mul_pow,ht,ha]
    ring
  have h1 := congrArg C ht
  have h2 := congrArg C hb
  rw [map_mul,map_ofNat] at h1
  rw [map_pow] at h2
  unfold quadratic
  linear_combination -X*h1-h2

lemma Active.families (h : Active S B D A u) (hp : Six P S B L E) (he : S=T F*D)
    (hm : D.Monic) (h3 : D.natDegree=3) (hd : X∣D ∨ X-1∣D) : Families D := by
  have hy : (X-1:F[X]).Monic := by simpa using monic_X_sub_C (1:F)
  have h1 : (X-1:F[X]).natDegree=1 := natDegree_X_sub_C 1
  by_cases hx : X∣D
  · by_cases hr : X-1∣D
    · exact .inr (.inl (lin_factor hm h3 (monic_X.mul hy)
        (by rw [monic_X.natDegree_mul hy,natDegree_X,h1]) (coprime01.mul_dvd hx hr)))
    obtain ⟨a,b,heq⟩ := quad_factor hm h3 monic_X natDegree_X hx
    have hb : b=0 := by
      by_contra hn
      exact left_case h hp he heq hn hr
    have hv : X∣quadratic a b := by rw [X_dvd_iff,coeff_zero_eq_eval_zero];simp [quadratic,hb]
    left
    apply lin_factor hm h3 (monic_X.pow 2) (natDegree_X_pow _)
    rw [sq,heq]
    exact mul_dvd_mul_left _ hv
  have hr := hd.resolve_left hx
  obtain ⟨a,b,heq⟩ := quad_factor hm h3 hy h1 hr
  by_cases hh : 1+a+b=0
  · have hv : X-1∣quadratic a b := by
      rw [← map_one C,dvd_iff_isRoot,IsRoot]
      simpa [quadratic] using hh
    refine .inr (.inr (.inl (lin_factor hm h3 (hy.pow 2) (deg_right 2) ?_)))
    rw [sq,heq]
    exact mul_dvd_mul_left _ hv
  exact .inr (.inr (.inr ⟨a/2,by rw [heq,double_quad (right_case h hp he heq hh hx)]⟩))

omit [CharP F 13] in
lemma fourth {t : F} (he : S=T F*D) (hp : S^2=P) (hd : D=(X-1)*(X+C t)^2) :
    P=(X^3*(X-1)^4*(X+C t))^4 := by
  rw [← hp,he,T,hd]
  ring

def shapes (P : F[X]) : Prop :=
  (∃ t, P=X^16*(X-1)^14*(X+C t)^2) ∨
  (∃ t, P=X^14*(X-1)^16*(X+C t)^2) ∨
  (∃ t, P=X^12*(X-1)^18*(X+C t)^2) ∨
  (∃ t, P=(X^3*(X-1)^4*(X+C t))^4)

omit [CharP F 13] in
lemma Families.outputs (h : Families D) (he : S=T F*D) (hp : S^2=P) :
    shapes P := by
  rcases h with ⟨t,h⟩|⟨t,h⟩|⟨t,h⟩|⟨t,h⟩
  · exact .inl ⟨t,by rw [← hp,he,T,h];ring⟩
  · exact .inr (.inl ⟨t,by rw [← hp,he,T,h];ring⟩)
  · exact .inr (.inr (.inl ⟨t,by rw [← hp,he,T,h];ring⟩))
  exact .inr (.inr (.inr ⟨t,fourth he hp h⟩))

omit [CharP F 13] in
lemma Families.high (h : Families D) (he : S=T F*D) (hp : S^2=P) (hx : ¬X∣D) :
    (∃ t, P=X^12*(X-1)^18*(X+C t)^2) ∨
    (∃ t, P=(X^3*(X-1)^4*(X+C t))^4) := by
  rcases h with ⟨t,h⟩|⟨t,h⟩|⟨t,h⟩|⟨t,h⟩
  · exact (hx (by rw [h,sq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).elim
  · exact (hx (by rw [h];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).elim
  · exact .inl ⟨t,by rw [← hp,he,T,h];ring⟩
  exact .inr ⟨t,fourth he hp h⟩

end MF01.LastGate.ContactLift
