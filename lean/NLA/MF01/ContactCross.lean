import NLA.MF01.ContactThree
import NLA.MF01.ContactCubicRead

/-! Kernel of the two linear tests. For every nonzero solution v,
the cross product is a scalar multiple of v, possibly by zero. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Single

@[ext] structure Vec (R : Type*) where
  x : R
  y : R
  z : R

namespace Vec
variable {R F : Type*}

def cross [Mul R] [Sub R] (p q : Vec R) : Vec R :=
  ⟨p.y*q.z-p.z*q.y,p.z*q.x-p.x*q.z,p.x*q.y-p.y*q.x⟩

def fmap (f : R → F) (p : Vec R) : Vec F := ⟨f p.x,f p.y,f p.z⟩

variable [Field F] (v p q : Vec F)

def dot := v.x*p.x+v.y*p.y+v.z*p.z
noncomputable def mix (u : Vec F[X]) := C v.x*u.x+C v.y*u.y+C v.z*u.z

lemma proportional (hn : v.x≠0 ∨ v.y≠0 ∨ v.z≠0) (hp : v.dot p=0) (hq : v.dot q=0) :
    ∃ t : F, cross p q=v.fmap (t*·) := by
  have h1 : v.x*(cross p q).y=v.y*(cross p q).x := by
    unfold dot at hp hq
    simp only [cross]
    linear_combination p.z*hq-q.z*hp
  have h2 : v.x*(cross p q).z=v.z*(cross p q).x := by
    unfold dot at hp hq
    simp only [cross]
    linear_combination q.y*hp-p.y*hq
  have h3 : v.y*(cross p q).z=v.z*(cross p q).y := by
    unfold dot at hp hq
    simp only [cross]
    linear_combination p.x*hq-q.x*hp
  rcases hn with h|h|h
  · refine ⟨(cross p q).x/v.x,?_⟩
    ext <;> simp only [fmap] <;> field_simp <;> first | linear_combination h1 |
      linear_combination h2
  · refine ⟨(cross p q).y/v.y,?_⟩
    ext <;> simp only [fmap] <;> field_simp <;> first | linear_combination -h1 |
      linear_combination h3
  refine ⟨(cross p q).z/v.z,?_⟩
  ext <;> simp only [fmap] <;> field_simp <;> first | linear_combination -h2 |
    linear_combination -h3

lemma mix_mul (t : F) (u : Vec F[X]) : (v.fmap (t*·)).mix u=C t*v.mix u := by
  simp only [mix,fmap,map_mul]
  ring

end Vec

variable {F : Type*} [Field F] {S B L E A : F[X]}

def Pass (S B L E : F[X]) : Prop :=
  ∃ u v : F, (u≠0 ∨ v≠0) ∧ LastRoot S B L E u v

lemma pass_scale (h : Tail S B A L E) (t : F) :
    Pass S B (C t*L) (C t*E) := by
  by_cases ht : t=0
  · refine ⟨0,1,.inr one_ne_zero,?_⟩
    rw [LastRoot]
    simpa [ht,lastForm,rem8] using (LowPart.const B 0)
  obtain ⟨u,v,hn,hr⟩ := h.root
  refine ⟨t*u,v,hn.imp_left (mul_ne_zero ht),?_⟩
  have he : lastForm S B (C t*L) (C t*E) (t*u) v=C (t^2)*lastForm S B L E u v := by
    simp only [lastForm,map_mul,map_pow]
    ring
  rw [LastRoot,rem8,he,coeff_C_mul,map_mul,mul_assoc,← mul_sub]
  exact LowPart.scale hr _

lemma Pass.end_tests (h : Pass S B L E) :
    let r := rows S B L E
    det3 (r .sixth) (r .fifth) (r .skew)=0 ∧ resultant2 (r .sixth) (r .fifth)=0 := by
  obtain ⟨_,_,hn,hr⟩ := h
  exact ⟨det_zero hn (eval_rows hr _) (eval_rows hr _) (eval_rows hr _),
    resultant_zero hn (eval_rows hr _) (eval_rows hr _)⟩

end MF01.LastGate.ContactLift.Single
