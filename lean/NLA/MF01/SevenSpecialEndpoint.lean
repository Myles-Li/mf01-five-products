import NLA.MF01.SevenSpecialLift

/-! Recover the endpoint equation before imposing it on the normalized
solution. A surviving critical input has a primitive seventh root as scale. -/
open Polynomial
namespace MF01.Seven
open LastGate Digits13.Form Special Special.Code
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}
variable {x y z w : F}

omit [CharP F 13] in
lemma normalized_contact {r : Core F a b} (hw : w≠0)
    (he : (series x y z oneList).comp (C w*X)=r.top)
    (h : r.top.eval 1+r.θ=0) : Contact x y z (1/w) (r.θ/w^19) := by
  intro _
  rw [← he,eval_comp,eval_mul,eval_C,eval_X,mul_one,series_high] at h
  simp only [eval_add,eval_mul,eval_pow,eval_one,eval_X,eval_C,eval_ofNat] at h
  simp only [div_pow,one_pow]
  field_simp
  linear_combination h

lemma seven (hq : w^2+3*w+1=0) : w^7=1 := by
  linear_combination (w^5-3*w^4+8*w^3-21*w^2+55*w-144)*hq+(29*w+11)*(zero13 (F:=F))

lemma recover_scale (hw : w≠0) (hd : (1/w)^13=2*z) (hq : z^2+8*z+10=0) :
    w=2*z ∧ w^2+3*w+1=0 ∧ z=7*w := by
  have hv : (2*z)^2+3*(2*z)+1=0 := by
    linear_combination 4*hq-(2*z+3)*(zero13 (F:=F))
  have h7 := seven hv
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have he : 1/w*(2*z)=1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n:=13)
    rw [sub_pow_char (p:=13),mul_pow,hd,one_pow,← pow_succ',show 13+1=7*2 by decide,
      pow_mul,h7,one_pow,sub_self]
  have he' : w=2*z := by field_simp at he;exact he.symm
  rw [he']
  exact ⟨rfl,hv,by linear_combination -z*(zero13 (F:=F))⟩

lemma Critical.exact_form {r : Core F a b} (h : Critical r.top) (hu : r.top.natDegree=7)
    (hp : Covered a b) (hb : 14≤b) :
    r.d=1 ∧ r.θ=0 ∧ ∃ w : F, w^2+3*w+1=0 ∧
      (series (w+8) (12-7*w) (7*w) oneList).comp (C w*X)=r.top := by
  have hd := h.separate hu
  obtain ⟨M,-,-,hm⟩ := r.separate_shape hp hd
  have ht : r.top.eval 1+r.θ=0 := by
    rw [hm]
    simp [zero_pow (show b-13≠0 by omega)]
  obtain ⟨x,y,z,w,hw,he,hs⟩ := h.normal hu
  rw [hd] at hs
  obtain ⟨-,hv,hd',hq,hx,hy⟩ := hs.contact (normalized_contact hw he ht)
  obtain ⟨hw',hq',hz⟩ := recover_scale hw hd' hq
  refine ⟨hd,(div_eq_zero_iff.mp hv).resolve_right (pow_ne_zero _ hw),w,hq',?_⟩
  rwa [hx,hy,← hw',hz] at he

end MF01.Seven
