import NLA.MF01.JetLastData19

namespace MF01.Hermite19.Jets.Cubic.Last
open JetRadix.Tri.Even Co Ordinary

variable {F : Type*} [Field F] [CharP F 19] {v : F}

omit [CharP F 19] in
lemma at_minus (v : F) (x y : Co) : atV v (minus x y)=atV v x-atV v y := by
  simp only [atV,minus,Int.cast_sub]
  ring

omit [CharP F 19] in
lemma at_minor (hr : relation v) (x y p q : Co) :
    atV v (Co.minor x y p q)=atV v x*atV v q-atV v y*atV v p := by
  rw [Co.minor,at_minus,at_times _ hr,at_times _ hr]

lemma inv (hr : relation v) {p q : Co} (h : congruent (Co.times p q) 1) :
    atV v p ≠ 0 := by
  intro he
  have hv := checked (v:=v) h
  rw [at_times _ hr,he,zero_mul,Int.cast_one] at hv
  exact zero_ne_one hv

def detA := Co.minus (Co.times a10 (Co.minor a21 a22 a31 a32))
  (Co.times a11 (Co.minor a20 a22 a30 a32))

def detZ := Co.minor z23 z24 z33 z34

lemma units (hr : relation v) :
    atV v detA≠0 ∧ atV v detZ≠0 ∧ atV v z10≠0 ∧ atV v b28≠0 ∧ atV v b15≠0 := by
  refine ⟨inv hr (q:=⟨5,7,7⟩) ?_,inv hr (q:=⟨9,7,14⟩) ?_,inv hr (q:=⟨0,13,3⟩) ?_,
    inv hr (q:=⟨6,14,5⟩) ?_,inv hr (q:=⟨11,7,18⟩) ?_⟩ <;> unfold congruent <;> decide +kernel

lemma kernelA (hr : relation v) {x y z : F}
    (e1 : atV v a10*x+atV v a11*y=0)
    (e2 : atV v a20*x+atV v a21*y+atV v a22*z=0)
    (e3 : atV v a30*x+atV v a31*y+atV v a32*z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  have h := (units hr).1
  rw [detA,at_minus,at_times _ hr,at_times _ hr,at_minor hr,at_minor hr] at h
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ h
  · linear_combination (atV v a21*atV v a32-atV v a22*atV v a31)*e1-
      atV v a11*atV v a32*e2+atV v a11*atV v a22*e3
  · linear_combination -(atV v a20*atV v a32-atV v a22*atV v a30)*e1+
      atV v a10*atV v a32*e2-atV v a10*atV v a22*e3
  linear_combination (atV v a20*atV v a31-atV v a21*atV v a30)*e1+
    (atV v a11*atV v a30-atV v a10*atV v a31)*e2+
    (atV v a10*atV v a21-atV v a11*atV v a20)*e3

end MF01.Hermite19.Jets.Cubic.Last
