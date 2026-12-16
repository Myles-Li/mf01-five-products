import NLA.MF01.JetTriPacket19

namespace MF01.JetRadix.Tri.Even
open Hermite19.Jets.Cubic Co

def by19 (q : Co) : Co := ⟨q.c/19,q.x/19,q.y/19⟩
def x19 (q : Co) : Co := ⟨q.c*19,q.x*19,q.y*19⟩

def projection (i j : ℕ) : Packet :=
  combine (minor (r21 i) (r21 j) (r25 i) (r25 j))
    (minor (r25 i) (r25 j) (r19 i) (r19 j))
    (minor (r19 i) (r19 j) (r21 i) (r21 j)) r19 r21 r25

def beta := projection 11 1
def tau := projection 1 10
def determinant := beta 10

local instance : DecidableEq (Tri ℤ) := fun a b =>
  match a,b with
  | ⟨x,y,z⟩,⟨u,v,w⟩ =>
    if h : x=u ∧ y=v ∧ z=w then isTrue (by rw [h.1,h.2.1,h.2.2])
    else isFalse (by intro he;cases he;exact h ⟨rfl,rfl,rfl⟩)

def clean (p : Packet) := p 0=Co.zero ∧ p 1=Co.zero ∧ p 2=Co.zero ∧ p 3=Co.zero
def divides (p : Co) := p=x19 (by19 p)

set_option maxRecDepth 12000

lemma collinear : clean beta ∧ clean tau ∧ beta 11=Co.zero ∧ tau 10=Co.zero ∧
    tau 11=determinant := by
  unfold clean
  decide +kernel

lemma divisible : divides (beta 4) ∧ divides (tau 4) ∧ divides (r19 4) ∧
    divides (r19 0) := by
  unfold divides
  decide +kernel

variable {R : Type*} [CommRing R] (z a b v u w : R)

structure Residues : Prop where
  first : action z a b v u w r19=0
  second : action z a b v u w r21=0
  third : action z a b v u w r25=0

lemma projection_zero (hv : relation v) (h : Residues z a b v u w) (i j : ℕ) :
    action z a b v u w (projection i j)=0 := by
  rw [projection,combine_action _ _ _ _ _ _ hv,h.first,h.second,h.third,mul_zero,mul_zero,
    mul_zero,zero_add,zero_add]

lemma cubic_clean {p : Packet} (h : clean p) : cubic z a v p=0 := by
  unfold clean at h
  simp [cubic,h.1,h.2.1,h.2.2.1,h.2.2.2,at_zero]

lemma both (hv : relation v) (h : Residues z a b v u w) :
    quintic z a v beta*u+atV v determinant*b*w=0 ∧
    quintic z a v tau*u+atV v determinant*z^19*w=0 := by
  have hb : action z a b v u w beta=0 := projection_zero _ _ _ _ _ _ hv h 11 1
  have hq : action z a b v u w tau=0 := projection_zero _ _ _ _ _ _ hv h 1 10
  obtain ⟨cb,cq,hb',hq',hd⟩ := collinear
  rw [action,cubic_clean _ _ _ cb,hb',at_zero,zero_mul,zero_add,add_zero] at hb
  rw [action,cubic_clean _ _ _ cq,hq',hd,at_zero,zero_mul,zero_add,zero_add] at hq
  exact ⟨hb,hq⟩

lemma residual_map {T : Type*} [CommRing T] (f : R →+* T) (e : Packet) :
    f (action z a b v u w e)=action (f z) (f a) (f b) (f v) (f u) (f w) e := by
  simp only [action,cubic,quintic,atV,map_mul,map_pow,map_add,map_intCast]

end MF01.JetRadix.Tri.Even
