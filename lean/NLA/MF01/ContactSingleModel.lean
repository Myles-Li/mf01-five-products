import NLA.MF01.ContactColumns

/-! A single coefficient model for the two one-root cases. Position
zero denotes the order-twelve end and position one the order-fourteen end. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Single
open Digits13 Digits13.Form CrossLift

structure Model where
  b : Tables
  k : Tables
  n : Tables
  d : Tables
  l : Vec Tables
  e : Vec Tables
  sumL : Tables
  sumE : Tables
  q : Tables

def Check (p q : Form) : Prop := ∃ (b : Box) (n : ℕ), test b n (p-q)=true

lemma Check.eq {F : Type*} [Field F] [CharP F 13] {p q : Form} (h : Check p q) (x y z : F) :
    ev x y z p=ev x y z q := by
  obtain ⟨_,_,ht⟩ := h
  exact Form.same x y z ht

def U := X₃^2+X₁*X₃+X₂
def leftH := X₃^5*(X₃-1)^7
def rightH := X₃^6*(X₃-1)^6

namespace Model
variable (m : Model)

def first (l : Tables) := 2*cf l 3-cf m.b 7*cf l 4
def second (e : Tables) := cf e 7-cf m.b 7*cf e 8
def v := Vec.cross (m.l.fmap m.first) (m.e.fmap m.second)
def mix (a : Vec Tables) := m.v.x*stk a.x+m.v.y*stk a.y+m.v.z*stk a.z
def col (p : Tables) (i : ℕ) := cf p i-cf p 8*cf m.b i
def last (p : Tables) := 2*m.col p 3-cf m.b 7*m.col p 4
def equation (i : ℕ) : Quad Form := ⟨m.col m.k i,m.col m.sumE i,m.col m.q i⟩
def terminal : Quad Form := ⟨m.last m.k,m.last m.sumE,m.last m.q⟩

def det :=
  let p := m.equation 6
  let q := m.equation 5
  let t := m.terminal
  (p.b*q.c-p.c*q.b)*t.a+(p.c*q.a-p.a*q.c)*t.b+(p.a*q.b-p.b*q.a)*t.c

def res :=
  let p := m.equation 6
  let q := m.equation 5
  (p.a*q.c-p.c*q.a)^2-4*(p.a*q.b-p.b*q.a)*(p.b*q.c-p.c*q.b)

def Divides (p : Form) (l e : Tables) : Prop :=
  Check p (stk m.b*stk l+stk e) ∧ cf l 0=0 ∧ e.length≤9

structure Correct (s h r disc f g z : Form) : Prop where
  fourth : Check (stk m.b^2) (s+stk m.k)
  top : cf m.b 8=1
  lengths : m.b.length≤9 ∧ m.k.length≤8 ∧ m.n.length≤13
  rem : Check r (h*stk m.d+stk m.n)
  div0 : m.Divides (X₃^13-Data.tf) m.l.x m.e.x
  div1 : m.Divides h m.l.y m.e.y
  div2 : m.Divides (stk m.n) m.l.z m.e.z
  comL : Check (m.mix m.l) (stk m.sumL)
  comE : Check (m.mix m.e) (stk m.sumE)
  square : Check (stk m.sumL^2) (stk m.q)
  seventh : Check (cf m.k 7) (disc*f)
  minor : Check m.det g
  result : Check m.res z

end Model
end MF01.LastGate.ContactLift.Single
