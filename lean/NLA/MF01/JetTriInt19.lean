import NLA.MF01.JetTriEvenNormal19

/-! Exact integer arithmetic for the projected residual rows. -/
namespace MF01.JetRadix.Tri.Even
open Hermite19.Jets.Cubic

abbrev Co := Tri ℤ
abbrev Packet := ℕ → Co

namespace Co

def zero : Co := ⟨0,0,0⟩
def plus (p q : Co) : Co := ⟨p.c+q.c,p.x+q.x,p.y+q.y⟩
def minus (p q : Co) : Co := ⟨p.c-q.c,p.x-q.x,p.y-q.y⟩
def times (p q : Co) : Co :=
  let a := p.x*q.y+p.y*q.x
  let b := p.y*q.y
  ⟨p.c*q.c+231*a,p.c*q.x+p.x*q.c+77*a+231*b,
    p.c*q.y+p.x*q.x+p.y*q.c+77*b⟩

def minor (a b c d : Co) := minus (times a d) (times b c)

variable {R : Type*} [CommRing R] (v : R)
def atV (p : Co) : R := p.c+v*p.x+v^2*p.y

lemma at_zero : atV v zero=0 := by simp [atV,zero]
lemma at_plus (p q : Co) : atV v (plus p q)=atV v p+atV v q := by
  simp only [atV,plus,Int.cast_add]
  ring
lemma at_times (h : relation v) (p q : Co) :
    atV v (times p q)=atV v p*atV v q := by
  simp only [atV,times,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  unfold relation at h
  linear_combination -((p.x:R)*q.y+(p.y:R)*q.x+v*p.y*q.y)*h

end Co

open Co

def combine (A B C : Co) (x y z : Packet) : Packet := fun i =>
  plus (plus (Co.times A (x i)) (Co.times B (y i))) (Co.times C (z i))

variable {R : Type*} [CommRing R] (z a b v u w : R)

def cubic (e : Packet) :=
  atV v (e 0)*z^3+atV v (e 1)*z^2*a+atV v (e 2)*z*a^2+atV v (e 3)*a^3

def quintic (e : Packet) :=
  atV v (e 4)*z^5+atV v (e 5)*z^4*a+atV v (e 6)*z^3*a^2+
  atV v (e 7)*z^2*a^3+atV v (e 8)*z*a^4+atV v (e 9)*a^5

def action (e : Packet) :=
  (cubic z a v e+quintic z a v e)*u+(atV v (e 10)*b+atV v (e 11)*z^19)*w

set_option maxHeartbeats 900000 in
lemma combine_action (h : relation v) (A B C : Co) (e f g : Packet) :
    action z a b v u w (combine A B C e f g) =
      atV v A*action z a b v u w e+atV v B*action z a b v u w f+atV v C*action z a b v u w g := by
  simp only [action,cubic,quintic,combine,at_plus,at_times v h]
  ring

end MF01.JetRadix.Tri.Even
