import NLA.MF01.TwinsConic

/-! Solve for the common projective ratio from two independent
rows. The answer controls all rows to the product of the two
scales, without dividing by a nonunit in the coefficient ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
variable {A D Q : ι → R} {p q : R}

omit [IsDomain R] in
def Common (A D Q : ι → R) (p q : R) : Prop :=
  ∃ u v : R, (u≠0 ∨ v≠0) ∧ ∀ i, p*A i*u^2-2*D i*u*v+q*Q i*v^2=0

omit [IsDomain R] in
theorem Common.flip (h : Common A D Q p q) : Common Q D A q p := by
  obtain ⟨u,v,hn,he⟩ := h
  exact ⟨v,u,hn.symm,fun i => by linear_combination he i⟩

lemma Common.resolve (h : Common A D Q p q) {x y : ι} (hp : p≠0) (hq : q≠0)
    (hm : IsUnit (2*(A x*D y-A y*D x))) :
    ∃ r : R, ∀ i, Q i=2*r*D i-p*q*r^2*A i := by
  obtain ⟨u,v,hn,he⟩ := h
  have hv : v≠0 := by
    intro hv
    have hu := hn.resolve_right (not_not.mpr hv)
    have hk (i : ι) : A i=0 := by
      have ht := he i
      rw [hv,zero_pow (by decide : (2:ℕ)≠0),mul_zero,mul_zero,sub_zero,add_zero] at ht
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ hu))).resolve_left hp
    exact hm.ne_zero (by rw [hk x,hk y];ring)
  obtain ⟨s,hs⟩ := hm.exists_right_inv
  let r := (A x*Q y-A y*Q x)*s
  have hr : u=q*r*v := by
    have ht : 2*(A x*D y-A y*D x)*u=q*(A x*Q y-A y*Q x)*v := by
      apply mul_right_cancel₀ hv
      linear_combination A y*he x-A x*he y
    unfold r
    linear_combination s*ht-u*hs
  refine ⟨r,fun i => ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hq (pow_ne_zero 2 hv))
  have hi := he i
  rw [hr] at hi
  linear_combination hi

end MF01.LastGate.ContactLift.Ends.Twins
