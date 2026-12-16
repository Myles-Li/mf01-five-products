import NLA.MF01.JetLastUnits19

namespace MF01.Hermite19.Jets.Cubic.Last
open JetRadix.Tri.Even Co Ordinary

variable {F : Type*} [Field F] [CharP F 19] {v : F}

def z0 := Co.minor z20 z23 z30 z33
def z1 := Co.minor z21 z23 z31 z33
def z2 := Co.minor z22 z23 z32 z33

def za : Co := ⟨0,9,5⟩
def zb : Co := ⟨3,5,13⟩
def zc : Co := ⟨11,5,10⟩
def zd : Co := ⟨5,5,3⟩

local infixl:70 " *₃ " => Co.times
local infixl:65 " +₃ " => Co.plus

lemma znorm :
    congruent (za *₃ z10 +₃ zc *₃ z0) 1 ∧
    congruent (za *₃ z11 +₃ zb *₃ z10 +₃ zc *₃ z1 +₃ zd *₃ z0) 0 ∧
    congruent (za *₃ z12 +₃ zb *₃ z11 +₃ zc *₃ z2 +₃ zd *₃ z1) 0 ∧
    congruent (zb *₃ z12 +₃ zd *₃ z2) 0 := by
  unfold congruent
  decide +kernel

lemma zfail (hr : relation v) (b : F)
    (h : atV v z10+atV v z11*b+atV v z12*b^2=0)
    (g : atV v z0+atV v z1*b+atV v z2*b^2=0) : False := by
  obtain ⟨e0,e1,e2,e3⟩ := znorm
  have h0 := checked (v:=v) e0
  have h1 := checked (v:=v) e1
  have h2 := checked (v:=v) e2
  have h3 := checked (v:=v) e3
  simp only [at_plus,at_times v hr,Int.cast_one,Int.cast_zero] at h0 h1 h2 h3
  apply one_ne_zero (α:=F)
  linear_combination (atV v za+atV v zb*b)*h+(atV v zc+atV v zd*b)*g-
    h0-b*h1-b^2*h2-b^3*h3

set_option maxHeartbeats 700000 in
lemma kernelZ (hr : relation v) {x y z b : F} (hc : z*b^2=0)
    (e1 : x*(atV v z10+atV v z11*b+atV v z12*b^2)=0)
    (e2 : x*(atV v z20+atV v z21*b+atV v z22*b^2)+atV v z23*y+atV v z24*z=0)
    (e3 : x*(atV v z30+atV v z31*b+atV v z32*b^2)+atV v z33*y+atV v z34*z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  have hx : x=0 := by
    by_contra hn
    have he := (mul_eq_zero.mp e1).resolve_left hn
    have hb : b≠0 := by
      intro hh
      exact (units hr).2.2.1 (by simpa [hh] using he)
    have hz := (mul_eq_zero.mp hc).resolve_right (pow_ne_zero 2 hb)
    apply zfail hr b he
    apply mul_left_cancel₀ hn
    rw [z0,z1,z2,at_minor hr,at_minor hr,at_minor hr]
    rw [hz] at e2 e3
    linear_combination atV v z33*e2-atV v z23*e3
  have hd := (units hr).2.1
  rw [detZ,at_minor hr] at hd
  rw [hx,zero_mul,zero_add] at e2 e3
  refine ⟨hx,?_,?_⟩ <;> apply mul_left_cancel₀ hd
  · linear_combination atV v z34*e2-atV v z24*e3
  linear_combination atV v z23*e3-atV v z33*e2

end MF01.Hermite19.Jets.Cubic.Last
